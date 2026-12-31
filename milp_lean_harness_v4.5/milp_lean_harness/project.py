"""Trusted project generator. No solver, no search, no changes to the proof."""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from model_io import text_input, validate, require, save
from read_mps import parse as read_mps
from read_lean import parse as read_lean, TEMPLATES, source
from compare_models import compare
from render_model import render, pair, optional, render_compact, fits_nat
from generate_statement import generate, parse_percent
from feasibility import analyze
from real_goal import real_goal


def put(path, text):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(text.encode("utf-8"))


def vector_source(values, header, sparse, nat, column_names):
    exact = "(((lookup p.1).1.toNat : Int),1)" if nat else "lookup p.1"
    # Lean's parseSolution returns nonzeros in MPS column order.
    vals = [f'("{v}",{pair(values[v])})' for v in column_names if values[v]]
    chunks = ",\n  ".join("["+", ".join(vals[i:i+80])+"]" for i in range(0,len(vals),80))
    return f"""
def supplied := include_str "data" / "candidate.sol"
def nonzero : Terms := ([{chunks}] : List Terms).flatten
def records := parsed.bind fun d => parseSolution supplied (d.columns.map Column.name) {str(sparse).lower()}

def table : Std.HashMap String Q := Std.HashMap.ofList nonzero
def lookup (v : String) := table.getD v zero

def SolutionMatch : Prop :=
  records = some ({optional(header)},nonzero) ∧
  ∀ p ∈ nonzero, {exact} = p.2
theorem solution_match : SolutionMatch := by unfold SolutionMatch; native_decide
"""


def join_goal(statement, nat, sol, gap, p):
    ns = "MilpGoal.Statement"
    tail = "end "+ns+"\n"
    assert statement.endswith(tail)
    section = statement[:-len(tail)]
    if sol and nat:
        section += f"""
theorem feasible_solution : Feasible solution := by native_decide
theorem objective_value : objective solution = {p} := by native_decide

abbrev Obligation := DualBound
theorem finish (h : Obligation) : Target := by
"""
        if gap:
            section += """  refine ⟨rfl, feasible_solution, objective_value, h, ?_⟩
  rw [objective_value]
  unfold GapWithin
  decide
"""
        else:
            section += """  exact ⟨rfl, feasible_solution, objective_value, h⟩
"""
    else:
        section += """
abbrev Obligation := Target
theorem finish (h : Obligation) : Target := h
"""
    if gap and nat and sol:
        section += """theorem comparison : GapWithin (objective solution) := by
  rw [objective_value]
  unfold GapWithin
  decide
"""
    return section + "\n" + tail


def certificate():
    return """import Preflight
import Derivation

theorem verified_milp : CheckedInputs ∧ MilpGoal.Statement.Target :=
  ⟨verified_inputs, MilpGoal.Statement.finish MilpProof.result⟩

#print axioms verified_milp
"""


def create(dest, mps, sol=None, percent=None, sparse="auto", marker="one",
           tol=Fraction(1,1000000), diagnostic=False, stack=65536, compact_real=False):
    mps_text = text_input(mps)
    m = validate(read_mps(mps_text, "free", marker))
    info=None
    if sol:
        info,values,header=analyze(m,sol,tol,sparse)
        save(dest/"diagnostics.json",info)
        if diagnostic or info["status"]=="rejected":
            return {"diagnostic":info}
    elif diagnostic or percent is not None or sparse!="auto":
        raise ValueError("diagnostics, gap, and solution format options require -s")
    force_real = bool(info and info["status"] != "original_exact")
    if compact_real:
        require(force_real or not fits_nat(m),
                "--compact-real requires a Real-profile instance. Omit the flag for this Nat model.")
        text, data = render_compact(m)
        put(dest/"data/model.tsv", data)
        del data
        nat = False
    else:
        text, nat = render(m, force_real=force_real)
    put(dest/"Model.lean",text)
    report = compare(m,read_lean(dest/"Model.lean"))
    require(report["status"]=="MATCH",str(report["differences"][:5]))
    put(dest/"data/model.mps",mps_text)
    put(dest/"Reader.lean",source(TEMPLATES/"Reader.lean"))
    inputs = f'''import Model
import Reader

namespace Source
def raw := include_str "data" / "model.mps"
def parsed := parse raw {str(marker == "one").lower()}

''' + source(TEMPLATES/("nat_check.txt" if nat else "real_check.txt"))
    p = None
    gap = parse_percent(percent) if percent is not None else Fraction(0)
    if sol:
        put(dest/"data/candidate.sol",text_input(sol))
        p = Fraction(info["original"]["objective"])
        inputs += vector_source(values,header,sparse!="dense",nat,m["variables"])
    put(dest/"Inputs.lean",inputs+"\nend Source\n")
    if sol and not nat:
        goal,title=real_goal(m,info,gap,sha256((dest/"Model.lean").read_bytes()).hexdigest())
    else:
        goal,title=generate(dest/"Model.lean",sol,percent,sol is not None and sparse!="dense","Statement",checked_input=True,known_p=p)
        goal=join_goal(goal,nat,sol,gap,p)
    put(dest/"Statement.lean",goal)
    propositions=["Source.ModelMatch"]
    proofs=["Source.model_match"]
    if sol:
        propositions.append("Source.SolutionMatch")
        proofs.append("Source.solution_match")
        if not nat:
            propositions.append("MilpGoal.Statement.InputChecks")
            proofs.append("MilpGoal.Statement.input_checks")
        if nat or info["status"]!="tolerance_only":
            propositions.append(("Cert.Feasible" if nat else "MilpGoal.Statement.Feasible")+" MilpGoal.Statement.solution")
            proofs.append("MilpGoal.Statement.feasible_solution")
        propositions.append("MilpGoal.Statement.objective MilpGoal.Statement.solution = "+(str(p) if nat else "(MilpGoal.Statement.candidateValue : ℝ)"))
        proofs.append("MilpGoal.Statement.objective_value")
        if gap:
            propositions.append("MilpGoal.Statement.GapWithin (MilpGoal.Statement.objective MilpGoal.Statement.solution)" if nat else "MilpGoal.Statement.Comparison")
            proofs.append("MilpGoal.Statement.comparison")
    prop=" ∧\n    ".join(propositions)
    term=("⟨"+", ".join(proofs)+"⟩") if len(proofs)>1 else proofs[0]
    put(dest/"Preflight.lean",f"""import Statement

def CheckedInputs : Prop := {prop}
theorem verified_inputs : CheckedInputs := {term}
#print axioms verified_inputs
""")
    put(dest/"Certificate.lean",certificate())
    put(dest/"lean-toolchain","leanprover/lean4:v4.19.0\n")
    lake = '''name = "MilpInstance"
version = "1.0.0"
defaultTargets = ["Certificate"]

[[lean_lib]]
name = "Certificate"
roots = ["Model", "Reader", "Inputs", "Statement", "Preflight", "Derivation", "Certificate"]
'''
    lake += f'moreLeanArgs = ["-s", "{stack}"]\n'
    if not nat:
        lake += '''
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.19.0"
'''
    put(dest/"lakefile.toml",lake)
    opening = "open Cert" if nat else "open Portable"
    put(dest/"Derivation.lean.example",f"""import Statement

{opening}
open MilpGoal.Statement

-- Replace the comment below with the proof. Additional lemmas may precede this theorem.
theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  -- your proof
""")
    report.update(profile="Nat" if nat else "Real", goal=title, marker_upper=marker,
                  sparse=sparse, gap_fraction=str(gap) if sol else None,
                  input_sha256=sha256(mps.read_bytes()).hexdigest(),
                  solution_sha256=sha256(sol.read_bytes()).hexdigest() if sol else None)
    report.update(stack_kib=stack)
    if compact_real:
        report.update(model_encoding="compact-real-v1",
                      payload_sha256=sha256((dest/"data/model.tsv").read_bytes()).hexdigest())
    if info:
        report.update(status_of_candidate=info["status"],omitted_count=info["omitted_count"],
                      feasibility_tolerance=str(tol),candidate_source="supplied",
                      original_violations=info["original"]["violation_count"])
    save(dest/"audit.json",report)
    return report
