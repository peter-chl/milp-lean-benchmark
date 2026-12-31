"""Generate an executable rational primal checker and lift its result to real semantics."""
from fractions import Fraction
from generate_statement import threshold, literal, percent_label
from read_lean import source, TEMPLATES


def real_goal(m, info, gap, fingerprint):
    minimum=m["objective"]["sense"]=="min"
    direction="min" if minimum else "max"
    status=info["status"]
    exact=status!="tolerance_only"
    p=Fraction(info["original"]["objective"])
    d=threshold(p,m["objective"]["sense"],gap)
    tol=Fraction(info["tolerance"])
    title=(("Global optimality" if not gap else "SCIP gap at most "+percent_label(gap))+
           " for supplied solution" if exact else "TOLERANCE ONLY — objective comparison against exact feasible assignments")
    op="(dual : ℝ) ≤ objective x" if minimum else "objective x ≤ (dual : ℝ)"
    if not gap:
        op="objective solution ≤ objective x" if minimum else "objective x ≤ objective solution"
    text=f"""import Inputs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order

-- Model.lean SHA-256 {fingerprint}
-- {title}
namespace MilpGoal.Statement
""" + source(TEMPLATES/"real_semantics.txt") + "\nend\n\n" + source(TEMPLATES/"rational_check.txt")
    text+=f"""
def tolerance : ℚ := {literal(tol)}
def originalQ : QVal := fun v => qscalar (Source.lookup v)
noncomputable def solution : Val := liftVal originalQ
def candidateValue : ℚ := {literal(p)}
def dual : ℚ := {literal(d)}

def InputChecks : Prop :=
  Within originalQ tolerance ∧
  qobjective originalQ = candidateValue"""
    text+=" ∧\n  " + ("" if exact else "¬ ") + "Within originalQ 0"
    text+="""

theorem input_checks : InputChecks := by unfold InputChecks; native_decide

theorem objective_value : objective solution = (candidateValue : ℝ) := by
  rw [solution, castObjective, input_checks.2.1]
"""
    if exact:
        text+="""
theorem feasible_solution : Feasible solution :=
  exactFeasible originalQ input_checks.2.2
"""
    if gap:
        text+=f"""
-- Arithmetic for the fixed threshold. A certified primal gap requires exact feasibility.
def Comparison : Prop :=
  |candidateValue - dual| = {literal(abs(p-d))} ∧
  ((candidateValue = 0 ∧ dual = 0) ∨
   (0 < candidateValue * dual ∧
    |candidateValue - dual| / min |candidateValue| |dual| = {literal(gap)} ∧
    |candidateValue - dual| / min |candidateValue| |dual| ≤ {literal(gap)}))
theorem comparison : Comparison := by unfold Comparison; native_decide
"""
    text+=f"""
-- Every competing assignment must satisfy the original, exact MILP.
def DualBound : Prop := ∀ x : Val, Feasible x → {op}

-- {title}
def Target : Prop :=
  model.direction = .{direction} ∧ InputChecks ∧
"""
    if exact:
        text+="  Feasible solution ∧\n"
    text+="  objective solution = (candidateValue : ℝ) ∧\n  DualBound"
    if gap:
        text+=" ∧ Comparison"
    text+="""

abbrev Obligation := DualBound
theorem finish (h : Obligation) : Target :=
  ⟨rfl, input_checks, """
    text+=("feasible_solution, " if exact else "")+"objective_value, h"+(", comparison" if gap else "")+"⟩\n\nend MilpGoal.Statement\n"
    return text, f"{title}, value = {p}, required {'lower' if minimum else 'upper'} bound = {d}"
