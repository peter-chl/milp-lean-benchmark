import Statement

open Portable MilpGoal.Statement

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  rintro ⟨x,hx⟩
  have h := hx.1 ⟨"x",.continuous,some (1,1),none⟩ (List.Mem.head _)
  have lo := h.2.1 (1,1) rfl
  have hi := hx.2 cap (List.Mem.head _)
  change scalar (1,1) ≤ x "x" at lo
  change scalar (1,1) * x "x" + 0 ≤ scalar (0,1) at hi
  simp [scalar] at lo hi
  exact (not_le.mpr zero_lt_one) (le_trans lo hi)
