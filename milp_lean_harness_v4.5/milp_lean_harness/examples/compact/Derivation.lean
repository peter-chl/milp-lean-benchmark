import Statement
import Mathlib.Tactic.Linarith

open Portable MilpGoal.Statement

-- Structural equality lets native_decide check membership in the decoded model.
deriving instance DecidableEq for Domain, Sense, Variable, Row

private def xColumn : Variable := ⟨"x", .integer, some (0,1), some (1,1)⟩
private def linkRow : Row :=
  ⟨"link", .le, (0,1), some (-2,1), [("x",(2,1)), ("y",(-1,1))]⟩

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro z hz
  have col := hz.1 xColumn (by native_decide)
  have upper := col.2.2 (1,1) rfl
  have link := hz.2 linkRow (by native_decide)
  have offset : model.offset = (1,4) := by native_decide
  have cost : model.objective = [("x",(-3,2)), ("y",(1,4))] := by native_decide
  rw [objective_value, objective, offset, cost]
  norm_num [candidateValue, xColumn, rowOK, linkRow, scalar, linear] at upper link ⊢
  linarith [link.1]
