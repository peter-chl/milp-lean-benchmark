import Model
import Mathlib.Data.Real.Basic

-- Generated proof obligation. Prove MilpGoal.Gap.Target in a separate file.
-- SHA-256 of Model.lean: 2a4cc6c2a035bc4949733556b8b0a43f1b83bcc2c1c54df760baf1787571a887
namespace MilpGoal.Gap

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

def dual : ℝ := (210021 / 40000)
def DualBound : Prop := ∀ x : Val, Feasible x → objective x ≤ dual

def GapWithin (P : ℝ) : Prop :=
  |P - dual| = (21 / 40000) ∧
  ((P = 0 ∧ dual = 0) ∨
    (0 < P * dual ∧
     10000 * |P - dual| = 1 * min |P| |dual| ∧
     10000 * |P - dual| ≤ 1 * min |P| |dual|))

-- SCIP relative gap at most 0.01% (fraction 1/10000)
def Target : Prop :=
  model.direction = .max ∧
  Feasible solution ∧
  objective solution = (21 / 4) ∧
  DualBound ∧
  GapWithin (objective solution)

end

end MilpGoal.Gap
