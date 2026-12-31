import Statement

open Cert MilpGoal.Statement

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro z hz
  have eq := hz.1 balance (by native_decide)
  have up := hz.2 ⟨.up,"y",1⟩ (by native_decide)
  change 1 * z "x" + (1 * z "y" + 0) = 0 + 10001 at eq
  change z "y" ≤ 1 at up
  change 10000 ≤ 1 * (1 * z "x" + 0)
  omega
