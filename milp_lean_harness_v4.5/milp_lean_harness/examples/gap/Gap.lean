import Model

-- Generated proof obligation. Prove MilpGoal.Gap.Target in a separate file.
-- SHA-256 of Model.lean: 4f43eb6ea8f4a489561ae7dfab1c6c26449311b910ad0b57174398aa70cd26c2
namespace MilpGoal.Gap

open Cert

def objective (x : Val) : Nat := eval x model.obj

-- Exact supplied vector. Every unlisted column has value zero.
private def entries : Array (Array (String × Nat)) := #[
  #[("x", 10001)]
]

private def table : Std.HashMap String Nat :=
  entries.foldl (fun m chunk => chunk.foldl (fun t p => t.insert p.1 p.2) m) {}

def solution : Val := fun v => table.getD v 0

-- The required dual bound is 10000. The denominator is cleared exactly.
def DualBound : Prop := ∀ x : Val, Feasible x → 10000 ≤ 1 * objective x

-- Both objectives are nonnegative. For a common positive scale k,
-- |kP - kD| / min(kP,kD) equals the relative gap when both are positive.
def GapWithin (P : Nat) : Prop :=
  let a := 1 * P
  let b : Nat := 10000
  -- Check |P - D| = 1, then the exact ratio and tolerance.
  1 * (max a b - min a b) = 1 * 1 ∧
  ((a = 0 ∧ b = 0) ∨
    (0 < a * b ∧
     10000 * (max a b - min a b) = 1 * min a b ∧
     10000 * (max a b - min a b) ≤ 1 * min a b))

-- SCIP relative gap at most 0.01% (fraction 1/10000)
def Target : Prop :=
  model.minimize = true ∧
  Feasible solution ∧
  objective solution = 10001 ∧
  DualBound ∧
  GapWithin (objective solution)

end MilpGoal.Gap
