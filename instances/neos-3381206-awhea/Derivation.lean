import Statement

open Cert
open MilpGoal.Statement

namespace Awhea

/- Explicit indexing of the MPS strings. All indices here are one-based
   except the block number k, which runs from 0 to 4. -/
def digits (n : Nat) : String :=
  (if n < 10 then "000" else if n < 100 then "00" else if n < 1000 then "0" else "")
    ++ toString n

def col (k i : Nat) : String := "C" ++ digits (475 * k + i)
def indices : List Nat := (List.range 475).map (· + 1)
def block (k : Nat) (js : List Nat) : Form := js.map fun i => (col k i, 1)

def totalRow (k n : Nat) : MatrixRow :=
  ⟨"R" ++ digits k, .eq, block k indices, [], n⟩

def localRow (i : Nat) : MatrixRow :=
  ⟨"R" ++ digits (4+i), .le,
    [(col 1 i,45), (col 2 i,36), (col 3 i,31), (col 4 i,14)], [(col 0 i,100)], 0⟩

def upper (k n i : Nat) : Limit := ⟨.up, col k i, n⟩

def indexed : Matrix :=
  ⟨true, "R0480", block 0 indices,
    totalRow 1 97 :: totalRow 2 610 :: totalRow 3 395 :: totalRow 4 211 ::
      indices.map localRow,
    indices.map (upper 0 1) ++
      (indices.map (upper 1 2) ++ indices.map (upper 2 2) ++
       indices.map (upper 3 3) ++ indices.map (upper 4 7))⟩

-- Equality of the entire matrix, including the order of all terms and names.
theorem schema : model = indexed := by native_decide

-- The four exhaustive cases of the integer row argument.
theorem strengthen (y a b c d : Nat) (hy : y ≤ 1)
    (h : 45*a + 36*b + 31*c + 14*d ≤ 100*y) :
    2*a + 2*b + c ≤ 4*y := by
  by_cases hz : y = 0
  · omega
  have hr : 36*(a+b) + 31*c ≤ 100 := by omega
  by_cases h0 : a+b = 0
  · omega
  by_cases h1 : a+b = 1
  · omega
  have h2 : a+b = 2 := by omega
  omega

theorem cut (x : Val) (hx : indexed.ok x) (i : Nat) (hi : i ∈ indices) :
    2*x (col 1 i) + 2*x (col 2 i) + x (col 3 i) ≤ 4*x (col 0 i) := by
  have hy := hx.2 (upper 0 1 i)
    (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  have hr := hx.1 (localRow i)
    (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))))
  apply strengthen (x (col 0 i)) _ _ _ (x (col 4 i)) hy
  simp only [localRow, MatrixRow.holds, eval, tot, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at hr
  omega

theorem block_cons (x : Val) (k i : Nat) (js : List Nat) :
    eval x (block k (i::js)) = x (col k i) + eval x (block k js) := by
  simp [block, eval, tot]

theorem sumCuts (x : Val) (js : List Nat)
    (h : ∀ i ∈ js, 2*x (col 1 i) + 2*x (col 2 i) + x (col 3 i) ≤ 4*x (col 0 i)) :
    2*eval x (block 1 js) + 2*eval x (block 2 js) + eval x (block 3 js)
      ≤ 4*eval x (block 0 js) := by
  induction js with
  | nil => simp [block, eval, tot]
  | cons i js ih =>
    have first := h i (.head _)
    have rest := ih (fun j hj => h j (.tail _ hj))
    simp only [block_cons]
    omega

theorem readTotal (x : Val) (k n : Nat) (h : (totalRow k n).holds x) :
    eval x (block k indices) = n := by
  change eval x (block k indices) = eval x [] + n at h
  rwa [show eval x [] = 0 from rfl, Nat.zero_add] at h

theorem lower (x : Val) (hx : indexed.ok x) : 453 ≤ eval x (block 0 indices) := by
  have r1 := readTotal x 1 97 (hx.1 _ (.head _))
  have r2 := readTotal x 2 610 (hx.1 _ (.tail _ (.head _)))
  have r3 := readTotal x 3 395 (hx.1 _ (.tail _ (.tail _ (.head _))))
  have hs := sumCuts x indices (cut x hx)
  rw [r1, r2, r3] at hs
  change 1809 ≤ 4 * eval x (block 0 indices) at hs
  omega

end Awhea

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x hx
  rw [objective_value, objective, Awhea.schema]
  unfold Feasible at hx
  rw [Awhea.schema] at hx
  exact Awhea.lower x hx

namespace Awhea

/- Supplementary checks for the tables in proof.md. -/
def fields : List (List String) :=
  ((Source.supplied.splitOn "\n").map Source.words).filter (fun ws => !ws.isEmpty)

def explicitNames : List String := fields.tail.map (fun ws => ws.headD "")

theorem inputCounts :
    model.rows.length = 479 ∧ model.bounds.length = 2375 ∧ model.obj.length = 475 ∧
    (model.rows.map (fun r => r.pos.length + r.neg.length)).sum = 4275 ∧
    fields.head? = some ["=obj=", "453.00000000"] ∧
    explicitNames = Source.nonzero.map Prod.fst ∧ explicitNames.length = 1235 ∧
    (model.bounds.filter (fun t => !explicitNames.contains t.var)).length = 1140 ∧
    (∀ t ∈ model.bounds, Source.lookup t.var = (Int.ofNat (solution t.var), 1)) ∧
    (∀ t ∈ model.bounds, (t.var ∈ explicitNames ↔ solution t.var ≠ 0)) := by
  native_decide

-- Tuple order: block 0, blocks 1 through 4, positive side of R(4+i).
abbrev Record := Nat × Nat × Nat × Nat × Nat × Nat

def entry (i : Nat) : Record :=
  (solution (col 0 i), solution (col 1 i), solution (col 2 i),
   solution (col 3 i), solution (col 4 i), eval solution (localRow i).pos)

def table : List (Record × Nat) :=
  [((0,0,0,0,0,  0), 22),
   ((1,0,0,3,0, 93),  2),
   ((1,0,1,2,0, 98),194),
   ((1,0,2,0,0, 72), 90),
   ((1,0,2,0,1, 86),  5),
   ((1,0,2,0,2,100),101),
   ((1,1,0,1,1, 90),  1),
   ((1,1,1,0,0, 81), 21),
   ((1,1,1,0,1, 95),  3),
   ((1,2,0,0,0, 90), 36)]

theorem solutionTable :
    indices.length = 475 ∧
    (∀ i ∈ indices, entry i ∈ table.map Prod.fst) ∧
    (∀ g ∈ table, (indices.map entry).count g.1 = g.2) ∧
    ([0,1,2,3,4].map (fun k => eval solution (block k indices))) = [453,97,610,395,211] := by
  native_decide

-- Each digit in the written proof selects a row of the table above.
-- Compare all positions with the input assignment, in original index order.
def codes : List String :=
  ["0222323220250225229320253",
   "2922223203275927952590553",
   "2322252222595524353592225",
   "2252322539352522503275532",
   "5523255227522503323522533",
   "2523392723292250923222205",
   "5525255553425922597520232",
   "2521222252033252532530233",
   "3225725253553323553223232",
   "3255935252923372022355333",
   "2323532232929525227520092",
   "2295235552222522932555359",
   "2722222798607252332222323",
   "3325322322335339330993772",
   "9933373752253295323223912",
   "3397225923923220932202225",
   "5352232222023925740422578",
   "3232222252322242222522952",
   "7522555258252522752552955"]

def decode (c : Char) : Option Record := (table[c.toNat - '0'.toNat]?).map Prod.fst

set_option synthInstance.maxSize 512 in
theorem positions :
    (codes.all (fun s => s.length == 25) = true) ∧
    ((codes.flatMap String.toList).all Char.isDigit = true) ∧
    (codes.flatMap String.toList).map decode =
    indices.map (fun i => some (entry i)) := by
  refine ⟨by native_decide, by native_decide, ?_⟩
  native_decide

end Awhea

-- In the positive-product branch, represent the relative gap by its
-- numerator and positive denominator. Compare fractions by cross products.
theorem MilpProof.gaps :
    (∀ x : Val, Feasible x → 453 ≤ objective x) ∧
    (let p := objective solution
     let d : Nat := 453
     let g := (Int.ofNat p - Int.ofNat d).natAbs
     p*d > 0 ∧ g = 0 ∧ min p d = 453 ∧
       g*1 = 0*min p d ∧ g*10000 ≤ 1*min p d) := by
  constructor
  · intro x hx
    have h := MilpProof.result x hx
    rwa [objective_value] at h
  · rw [objective_value]
    decide
