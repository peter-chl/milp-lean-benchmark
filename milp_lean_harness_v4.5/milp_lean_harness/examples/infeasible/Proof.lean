import Infeasible

open Cert

theorem infeasible : MilpGoal.Infeasible.Target := by
  rintro ⟨x, hx⟩
  have eq := hx.1 demand (by native_decide)
  have up := hx.2 ⟨.up,"x",1⟩ (by native_decide)
  change 1 * x "x" + 0 = 0 + 2 at eq
  change x "x" ≤ 1 at up
  omega

#print axioms infeasible
