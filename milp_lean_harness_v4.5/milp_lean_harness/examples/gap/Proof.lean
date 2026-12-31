import Gap

open Cert MilpGoal

theorem lower_bound (z : Val) (hz : Feasible z) : 10000 ≤ Gap.objective z := by
  have eq := hz.1 balance (by native_decide)
  have up := hz.2 ⟨.up,"y",1⟩ (by native_decide)
  change 1 * z "x" + (1 * z "y" + 0) = 0 + 10001 at eq
  change z "y" ≤ 1 at up
  change 10000 ≤ 1 * z "x" + 0
  omega

theorem meets_gap : Gap.Target := by
  have hp : Gap.objective Gap.solution = 10001 := by native_decide
  refine ⟨rfl, by native_decide, hp, ?_, ?_⟩
  · intro z hz
    have h := lower_bound z hz
    omega
  · rw [hp]
    unfold Gap.GapWithin
    decide

def better : Val := fun v => if v = "x" then 10000 else if v = "y" then 1 else 0

theorem strict_improvement : Feasible better ∧ Gap.objective better = 10000 ∧
    Gap.objective better < Gap.objective Gap.solution := by native_decide

#print axioms meets_gap
#print axioms strict_improvement
