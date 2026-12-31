import Std

namespace Cert

/-- All columns are marked integer, with a lower bound of zero or greater. -/
abbrev Val := String → Nat

def tot {α} (xs : List α) (f : α → Nat) := (xs.map f).sum
abbrev Term := String × Nat
abbrev Form := List Term

def eval (x : Val) (p : Form) := tot p fun a => a.2 * x a.1

inductive RowKind where | eq | le
deriving Inhabited, DecidableEq
structure MatrixRow where
  name : String
  kind : RowKind
  pos : Form
  neg : Form
  rhs : Nat
deriving Inhabited, DecidableEq

def MatrixRow.holds (r : MatrixRow) (x : Val) : Prop :=
  match r.kind with
  | .eq => eval x r.pos = eval x r.neg + r.rhs
  | .le => eval x r.pos ≤ eval x r.neg + r.rhs

inductive LimitKind where | up | low | fx
deriving Inhabited, DecidableEq
structure Limit where
  kind : LimitKind
  var : String
  n : Nat
deriving Inhabited, DecidableEq

def Limit.holds (b : Limit) (x : Val) : Prop :=
  match b.kind with
  | .up => x b.var ≤ b.n
  | .low => b.n ≤ x b.var
  | .fx => x b.var = b.n

structure Matrix where
  minimize : Bool
  objName : String
  obj : Form
  rows : List MatrixRow
  bounds : List Limit
deriving Inhabited, DecidableEq

def Matrix.ok (a : Matrix) (x : Val) : Prop :=
  (∀ r ∈ a.rows, r.holds x) ∧ (∀ b ∈ a.bounds, b.holds x)

instance (r : MatrixRow) (x : Val) : Decidable (r.holds x) := by
  unfold MatrixRow.holds
  split <;> infer_instance
instance (b : Limit) (x : Val) : Decidable (b.holds x) := by
  unfold Limit.holds
  split <;> infer_instance
instance (m : Matrix) (x : Val) : Decidable (m.ok x) := by
  unfold Matrix.ok
  infer_instance

/-- A compact list of explicit coefficient/name pairs, one term per line.
    The separately checked MPS reader below parses column-oriented input. -/
def terms (text : String) : Form :=
  ((text.splitOn "\n").filter (· != "")).map fun line =>
    match line.splitOn " " with
    | [n,v] => (v,n.toNat?.getD 0)
    | _ => ("INVALID",0)

def limits (text : String) : List Limit :=
  ((text.splitOn "\n").filter (· != "")).map fun line =>
    match line.splitOn " " with
    | ["LO",v,n] => ⟨.low,v,n.toNat?.getD 0⟩
    | ["UP",v,n] => ⟨.up,v,n.toNat?.getD 0⟩
    | ["FX",v,n] => ⟨.fx,v,n.toNat?.getD 0⟩
    | _ => ⟨.fx,"INVALID",0⟩


def Obj : Form := [("x", 1)]
def balance : MatrixRow := ⟨"balance", .eq, [("x", 1), ("y", 1)], [], 10001⟩
def rows : List MatrixRow := [balance]
def bounds : List Limit := limits "
UP x 10001
UP y 1
"
def model : Matrix := ⟨true, "Obj", Obj, rows, bounds⟩
abbrev Feasible := model.ok
end Cert
