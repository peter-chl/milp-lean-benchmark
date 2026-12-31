import Statement

open Portable MilpGoal.Statement

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro z hz
  rw [objective_value]
  have hx := hz.1 ⟨"x", .integer, some (0,1), some (1,1)⟩ (List.Mem.head _)
  have h := hx.2.1 (0,1) rfl
  change scalar (0,1) ≤ z "x" at h
  change ((0 : ℚ) : ℝ) ≤ scalar (0,1) + (scalar (1,1) * z "x" + 0)
  simpa [scalar] using h
