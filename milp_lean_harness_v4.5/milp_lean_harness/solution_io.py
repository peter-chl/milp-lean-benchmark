"""Read and check an exact primal vector against the named-milp/v1 data."""
import re
from fractions import Fraction

from model_io import require, text_input


def scalar(text):
    """Decimal, scientific notation (E or D) or integer fraction, with no float conversion."""
    require(re.fullmatch(r"[+-]?(?:(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eEdD][+-]?[0-9]+)?|[0-9]+/[0-9]+)", text),
            f"expected an exact number, got {text!r}")
    value = text.lower().replace("d", "e")
    if "e" in value:
        require(abs(int(value.split("e")[1])) <= 4000, "exponent too large")
    try:
        return Fraction(value)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc


def read_solution(path, variables, sparse=False, omitted=None):
    values = {}
    header = None
    for line_no, raw in enumerate(text_input(path).splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.lower().startswith("solution status:"):
            require(line.lower().split(":",1)[1].strip() in
                    {"optimal solution found", "feasible solution", "feasible solution found", "optimal", "feasible"},
                    f"line {line_no}: unsupported solution status")
            continue
        match = re.fullmatch(r"(?:=obj=|objective value:)\s*(\S+)", line, re.I)
        if match:
            require(header is None, f"line {line_no}: duplicate objective header")
            header = scalar(match[1])
            continue
        # SCIP may append an objective-coefficient annotation to an entry.
        line = re.sub(r"\s+\(obj:[^()]*\)$", "", line)
        parts = line.rsplit(None, 1)
        require(len(parts) == 2, f"line {line_no}: expected a column name and value")
        name, token = parts
        require(name in variables, f"line {line_no}: unknown column {name!r}")
        require(name not in values, f"line {line_no}: duplicate column {name!r}")
        values[name] = scalar(token)
    require(values or header is not None, "empty solution")
    missing = variables.keys() - values.keys()
    if omitted is not None:
        omitted.extend(sorted(missing))
    if missing and not sparse:
        raise ValueError(f"missing {len(missing)} columns, including {min(missing)!r}. "
                         "Use --sparse only if omitted entries denote zero.")
    for name in missing:
        values[name] = Fraction(0)
    return values, header


def evaluate(model, values, header):
    """Exact preflight. The generated Lean proposition still requires feasibility and value."""
    for v, bounds in model["variables"].items():
        n = values[v]
        if bounds["type"] == "integer":
            require(n.denominator == 1, f"{v}: fractional value in an integer column")
        lo, hi = bounds["lower"], bounds["upper"]
        require(lo is None or n >= Fraction(lo), f"{v}: {n} below lower bound {lo}")
        require(hi is None or n <= Fraction(hi), f"{v}: {n} above upper bound {hi}")

    def dot(terms):
        return sum((Fraction(c) * values[v] for v, c in terms.items() if values[v]), Fraction(0))

    for name, row in model["rows"].items():
        lhs = dot(row["coefficients"])
        b = Fraction(row["rhs"])
        sense = row["sense"]
        lo = b if sense != "L" else None
        hi = b if sense != "G" else None
        if row["range"] is not None:
            r = Fraction(row["range"])
            if sense == "L":
                lo = b - abs(r)
            elif sense == "G":
                hi = b + abs(r)
            else:
                lo, hi = sorted((b, b+r))
        require((lo is None or lo <= lhs) and (hi is None or lhs <= hi),
                f"{name}: activity {lhs} outside bounds [{lo}, {hi}]")
    obj = model["objective"]
    p = Fraction(obj["offset"]) + dot(obj["coefficients"])
    require(header is None or header == p, f"objective header {header} differs from computed {p}")
    return p
