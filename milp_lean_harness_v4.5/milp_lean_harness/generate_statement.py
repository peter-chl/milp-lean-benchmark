"""Generate a Lean proof target from Model.lean and an optional named solution."""
import argparse
import hashlib
import os
import re
import tempfile
from fractions import Fraction
from pathlib import Path

from model_io import main_guard, require, validate
from read_lean import TEMPLATES, parse, source
from solution_io import evaluate, read_solution, scalar


def parse_percent(text):
    value = scalar(text.strip().removesuffix("%").strip())
    require(value >= 0, "gap percentage must be nonnegative")
    return value / 100


def percent_label(gap):
    """Display a terminating percentage exactly, falling back to a rational."""
    rate = 100 * gap
    rest = rate.denominator
    for factor in (2, 5):
        while rest % factor == 0:
            rest //= factor
    if rest != 1:
        return f"({rate})%"
    units, rem = divmod(rate.numerator, rate.denominator)
    digits = []
    while rem:
        digit, rem = divmod(rem * 10, rate.denominator)
        digits.append(str(digit))
    decimal = "." + "".join(digits) if digits else ""
    return f"{units}{decimal}%"


def threshold(p, sense, gap):
    """Furthest dual bound on the permitted side of P for a finite SCIP gap."""
    factor = 1 + gap
    if (sense == "min" and p >= 0) or (sense == "max" and p < 0):
        return p / factor
    return p * factor


def literal(q):
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def solution_lean(values, portable):
    # Nonzero names are literal Lean strings. Model readers forbid escaped quotes/backslashes.
    ty = "ℝ" if portable else "Nat"
    terms = []
    for name, n in sorted(values.items()):
        require('"' not in name and "\\" not in name, "escaped column names are unsupported")
        if n:
            terms.append(f'("{name}", {literal(n)})')
    # Small arrays avoid deeply nested lists when many entries are nonzero.
    chunks = []
    for start in range(0, len(terms), 128):
        chunks.append("  #[" + ",\n    ".join(terms[start:start+128]) + "]")
    data = ",\n".join(chunks)
    return f"""-- Exact supplied vector. Every unlisted column has value zero.
private def entries : Array (Array (String × {ty})) := #[\n{data}\n]

private def table : Std.HashMap String {ty} :=
  entries.foldl (fun m chunk => chunk.foldl (fun t p => t.insert p.1 p.2) m) {{}}

def solution : Val := fun v => table.getD v 0

"""


def named_gap(p, d, gap, minimize):
    distance = abs(p - d)
    n, k = d.numerator, d.denominator
    expr = f"{n} ≤ {k} * objective x" if minimize else f"{k} * objective x ≤ {n}"
    return f"""-- The required dual bound is {d}. The denominator is cleared exactly.
def DualBound : Prop := ∀ x : Val, Feasible x → {expr}

-- Both objectives are nonnegative. For a common positive scale k,
-- |kP - kD| / min(kP,kD) equals the relative gap when both are positive.
def GapWithin (P : Nat) : Prop :=
  let a := {k} * P
  let b : Nat := {n}
  -- Check |P - D| = {distance}, then the exact ratio and tolerance.
  {distance.denominator} * (max a b - min a b) = {distance.numerator} * {k} ∧
  ((a = 0 ∧ b = 0) ∨
    (0 < a * b ∧
     {gap.denominator} * (max a b - min a b) = {gap.numerator} * min a b ∧
     {gap.denominator} * (max a b - min a b) ≤ {gap.numerator} * min a b))
"""


def real_gap(p, d, gap, minimize):
    expr = "dual ≤ objective x" if minimize else "objective x ≤ dual"
    return f"""def dual : ℝ := {literal(d)}
def DualBound : Prop := ∀ x : Val, Feasible x → {expr}

def GapWithin (P : ℝ) : Prop :=
  |P - dual| = {literal(abs(p - d))} ∧
  ((P = 0 ∧ dual = 0) ∨
    (0 < P * dual ∧
     {gap.denominator} * |P - dual| = {gap.numerator} * min |P| |dual| ∧
     {gap.denominator} * |P - dual| ≤ {gap.numerator} * min |P| |dual|))
"""


def generate(model_path, solution_path, percent, sparse, namespace, checked_input=False, known_p=None):
    require(model_path.name == "Model.lean", "use the standalone Model.lean source")
    require(re.fullmatch(r"[A-Z][A-Za-z0-9_]*", namespace),
            "output module must start with an uppercase letter and use letters, digits or underscores")
    require(namespace != "Model", "the generated module must be separate from Model.lean")
    gap = parse_percent(percent) if percent is not None else Fraction(0)
    if solution_path is None:
        require(percent is None and not sparse, "--gap-percent and --sparse require --solution")
    model = validate(parse(model_path))
    portable = source(model_path).startswith(source(TEMPLATES / "portable_core.txt"))
    minimize = model["objective"]["sense"] == "min"
    fingerprint = hashlib.sha256(model_path.read_bytes()).hexdigest()
    prefix = "import Inputs\n" if checked_input else "import Model\n"
    if portable:
        prefix += "import Mathlib.Data.Real.Basic\n"
    prefix += f"""
-- Generated proof obligation. Prove MilpGoal.{namespace}.Target in a separate file.
-- SHA-256 of Model.lean: {fingerprint}
namespace MilpGoal.{namespace}

"""
    if portable:
        prefix += source(TEMPLATES / "real_semantics.txt")
        direction = "model.direction = " + (".min" if minimize else ".max")
    else:
        prefix += "open Cert\n\ndef objective (x : Val) : Nat := eval x model.obj\n\n"
        direction = "model.minimize = " + ("true" if minimize else "false")
    suffix = ("\nend\n" if portable else "") + f"\nend MilpGoal.{namespace}\n"
    if solution_path is None:
        return prefix + """-- Infeasibility
def Target : Prop := ¬ ∃ x : Val, Feasible x
""" + suffix, "infeasibility"

    values, header = read_solution(solution_path, model["variables"], sparse)
    p = evaluate(model, values, header) if known_p is None else known_p
    d = threshold(p, model["objective"]["sense"], gap)
    if checked_input:
        val = "scalar (Source.lookup v)" if portable else "(Source.lookup v).1.toNat"
        prefix += f"def solution : Val := fun v => {val}\n\n"
    else:
        prefix += solution_lean(values, portable)
    if gap:
        prefix += real_gap(p, d, gap, minimize) if portable else named_gap(p, d, gap, minimize)
        title = f"SCIP relative gap at most {percent_label(gap)} (fraction {gap})"
        extra = " ∧\n  GapWithin (objective solution)"
    else:
        expr = "objective solution ≤ objective x" if minimize else "objective x ≤ objective solution"
        prefix += f"def DualBound : Prop := ∀ x : Val, Feasible x → {expr}\n"
        title = "Global optimality of this solution"
        extra = ""
    result = f"""
-- {title}
def Target : Prop :=
  {direction} ∧
  Feasible solution ∧
  objective solution = {literal(p)} ∧
  DualBound{extra}
"""
    side = "lower" if minimize else "upper"
    return prefix + result + suffix, f"{title}, P = {p}, required {side} bound = {d}"


def publish(path, content, check, force):
    if check:
        require(path.is_file() and path.read_bytes() == content.encode(),
                f"{path}: missing or different from the requested statement")
        return
    if path.exists() and path.read_bytes() == content.encode():
        return
    require(force or not path.exists(), f"{path} exists with different contents. Use --force to replace it")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
    try:
        temp.write_bytes(content.encode())
        if force:
            os.replace(temp, path)
        else:
            os.link(temp, path)
    finally:
        temp.unlink(missing_ok=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("model", type=Path, help="standalone Model.lean")
    cli.add_argument("--solution", "-s", type=Path, help="plain or gzip solution, omit for infeasibility")
    cli.add_argument("--gap-percent", "--gap", metavar="PERCENT",
                     help="percentage in [0,∞), e.g. 0.01 or 0.01%%. Default 0 for a supplied solution")
    cli.add_argument("--sparse", action="store_true", help="treat omitted solution names as zero")
    cli.add_argument("-o", "--output", type=Path, help="default Statement.lean beside the model")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--force", action="store_true", help="replace a different output file")
    mode.add_argument("--check", action="store_true", help="regenerate in memory and require byte equality")
    args = cli.parse_args()
    out = args.output or args.model.with_name("Statement.lean")
    require(out.suffix == ".lean", "output must be a .lean file")
    require(out.resolve() != args.model.resolve() and
            (args.solution is None or out.resolve() != args.solution.resolve()),
            "output would overwrite an input")
    content, title = generate(args.model, args.solution, args.gap_percent, args.sparse, out.stem)
    publish(out, content, args.check, args.force)
    print("Matched" if args.check else "Generated", out, f"(MilpGoal.{out.stem}.Target)")
    print("Proof obligation:", title)


if __name__ == "__main__":
    raise SystemExit(main_guard(main))
