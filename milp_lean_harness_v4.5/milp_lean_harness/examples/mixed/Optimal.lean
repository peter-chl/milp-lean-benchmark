import Model
import Mathlib.Data.Real.Basic

-- Generated proof obligation. Prove MilpGoal.Optimal.Target in a separate file.
-- SHA-256 of Model.lean: 2a4cc6c2a035bc4949733556b8b0a43f1b83bcc2c1c54df760baf1787571a887
namespace MilpGoal.Optimal

open Portable
noncomputable section

abbrev Val := String → ℝ

def scalar (q : Scalar) : ℝ := (q.1 : ℝ) / q.2

def linear (x : Val) (a : Terms) : ℝ :=
  (a.map fun term => scalar term.2 * x term.1).sum

def variableOK (x : Val) (v : Variable) : Prop :=
  (match v.domain with
   | .integer => ∃ k : ℤ, x v.name = (k : ℝ)
   | .continuous => True) ∧
  (∀ q ∈ v.lower, scalar q ≤ x v.name) ∧
  (∀ q ∈ v.upper, x v.name ≤ scalar q)

def rowOK (x : Val) (r : Row) : Prop :=
  let a := linear x r.coefficients
  let b := scalar r.rhs
  match r.sense, r.signedRange with
  | .eq, none => a = b
  | .le, none => a ≤ b
  | .ge, none => b ≤ a
  | .le, some t => b - |scalar t| ≤ a ∧ a ≤ b
  | .ge, some t => b ≤ a ∧ a ≤ b + |scalar t|
  | .eq, some t => min b (b + scalar t) ≤ a ∧ a ≤ max b (b + scalar t)

def Feasible (x : Val) : Prop :=
  (∀ v ∈ model.variables, variableOK x v) ∧ (∀ r ∈ model.rows, rowOK x r)

def objective (x : Val) : ℝ := scalar model.offset + linear x model.objective

-- Exact supplied vector. Every unlisted column has value zero.
private def entries : Array (Array (String × ℝ)) := #[
  #[("units", 4)]
]

private def table : Std.HashMap String ℝ :=
  entries.foldl (fun m chunk => chunk.foldl (fun t p => t.insert p.1 p.2) m) {}

def solution : Val := fun v => table.getD v 0

def DualBound : Prop := ∀ x : Val, Feasible x → objective x ≤ objective solution

-- Global optimality of this solution
def Target : Prop :=
  model.direction = .max ∧
  Feasible solution ∧
  objective solution = (21 / 4) ∧
  DualBound

end

end MilpGoal.Optimal
