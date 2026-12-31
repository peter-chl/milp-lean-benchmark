import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Portable MilpGoal.Statement
namespace MilpProof

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/- The seven entries are in the original order c1 through c7. -/
structure Col where
  name : String
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat

def part1 : List Col := [
  ⟨"x15", 74, 20, 85, 13, 35, 86, 41⟩,
  ⟨"x16", 49, 7, 47, 71, 61, 8, 64⟩,
  ⟨"x17", 12, 68, 67, 78, 66, 44, 82⟩,
  ⟨"x18", 93, 69, 59, 84, 78, 96, 24⟩,
  ⟨"x19", 56, 95, 84, 56, 46, 64, 48⟩,
  ⟨"x20", 16, 64, 59, 66, 89, 65, 41⟩,
  ⟨"x21", 39, 76, 19, 8, 61, 68, 29⟩,
  ⟨"x22", 77, 12, 8, 68, 25, 53, 93⟩,
  ⟨"x23", 56, 45, 50, 48, 55, 19, 64⟩,
  ⟨"x24", 73, 43, 66, 28, 16, 33, 39⟩,
  ⟨"x25", 1, 83, 5, 33, 81, 28, 92⟩,
  ⟨"x26", 3, 15, 51, 34, 35, 42, 86⟩,
  ⟨"x27", 68, 90, 51, 8, 96, 72, 64⟩,
  ⟨"x28", 61, 10, 64, 99, 23, 39, 45⟩,
  ⟨"x29", 8, 96, 64, 80, 83, 5, 87⟩]

def part2 : List Col := [
  ⟨"x30", 55, 98, 53, 74, 39, 77, 34⟩,
  ⟨"x31", 18, 53, 61, 2, 14, 37, 39⟩,
  ⟨"x32", 21, 1, 45, 10, 53, 89, 88⟩,
  ⟨"x33", 57, 2, 3, 96, 23, 7, 99⟩,
  ⟨"x34", 98, 58, 76, 41, 23, 78, 63⟩,
  ⟨"x35", 58, 24, 17, 98, 93, 10, 85⟩,
  ⟨"x36", 57, 90, 54, 74, 38, 78, 48⟩,
  ⟨"x37", 46, 29, 13, 39, 15, 10, 83⟩,
  ⟨"x38", 72, 57, 89, 91, 20, 96, 88⟩,
  ⟨"x39", 6, 19, 68, 85, 19, 55, 85⟩,
  ⟨"x40", 16, 73, 57, 95, 28, 1, 5⟩,
  ⟨"x41", 76, 89, 4, 96, 79, 64, 14⟩,
  ⟨"x42", 21, 31, 24, 1, 51, 61, 31⟩,
  ⟨"x43", 78, 12, 96, 80, 24, 63, 12⟩,
  ⟨"x44", 18, 34, 81, 90, 6, 90, 93⟩]

def part3 : List Col := [
  ⟨"x45", 11, 67, 36, 97, 3, 22, 55⟩,
  ⟨"x46", 58, 48, 54, 36, 47, 78, 1⟩,
  ⟨"x47", 59, 11, 3, 7, 61, 92, 2⟩,
  ⟨"x48", 25, 22, 82, 69, 60, 25, 22⟩,
  ⟨"x49", 32, 36, 33, 9, 71, 24, 93⟩,
  ⟨"x50", 14, 78, 88, 9, 63, 65, 49⟩,
  ⟨"x51", 16, 75, 1, 93, 26, 6, 35⟩,
  ⟨"x52", 3, 52, 29, 94, 66, 68, 25⟩,
  ⟨"x53", 60, 95, 4, 44, 71, 66, 39⟩,
  ⟨"x54", 12, 57, 48, 36, 63, 66, 1⟩,
  ⟨"x55", 7, 62, 51, 71, 56, 1, 77⟩,
  ⟨"x56", 42, 94, 14, 37, 32, 67, 43⟩,
  ⟨"x57", 98, 10, 86, 72, 39, 78, 7⟩,
  ⟨"x58", 34, 42, 64, 38, 31, 21, 42⟩,
  ⟨"x59", 33, 89, 73, 74, 64, 47, 36⟩]

def part4 : List Col := [
  ⟨"x60", 16, 11, 78, 89, 89, 17, 63⟩,
  ⟨"x61", 97, 77, 45, 37, 62, 89, 5⟩,
  ⟨"x62", 63, 85, 65, 24, 68, 77, 8⟩,
  ⟨"x63", 66, 30, 30, 88, 59, 88, 43⟩,
  ⟨"x64", 28, 82, 52, 77, 71, 54, 18⟩,
  ⟨"x65", 57, 20, 6, 61, 48, 10, 60⟩,
  ⟨"x66", 19, 52, 78, 80, 76, 87, 47⟩,
  ⟨"x67", 74, 78, 9, 2, 96, 88, 47⟩,
  ⟨"x68", 44, 6, 19, 60, 74, 80, 46⟩,
  ⟨"x69", 45, 57, 87, 87, 61, 76, 45⟩,
  ⟨"x70", 49, 65, 73, 80, 21, 9, 38⟩,
  ⟨"x71", 76, 79, 10, 74, 46, 83, 9⟩,
  ⟨"x72", 74, 83, 87, 42, 18, 95, 37⟩,
  ⟨"x73", 9, 16, 33, 2, 23, 86, 8⟩,
  ⟨"x74", 44, 67, 1, 37, 24, 24, 82⟩]

def cols := (part1 ++ part2) ++ (part3 ++ part4)

def w1 : Nat := 2264823073851821324
def w2 : Nat := 1210988094502800068
def w3 : Nat := 576254351986301161
def w4 : Nat := 2424174317287514383
def w5 : Nat := 1546214350069271921
def w6 : Nat := 3180755111723815817
def w7 : Nat := 3415052689582473419

def combine (a b c d e f g : Nat) : Nat :=
  w1*a + w2*b + w3*c + w4*d + w5*e + w6*f + w7*g

def weight (c : Col) : Nat := combine c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7

def targetSum := combine 1324 1554 1429 1686 1482 1613 1424

/- Enumerate all sums of each group before reducing to residues. -/
def sums : List Col → List Nat
  | [] => [0]
  | c :: cs =>
    let s := sums cs
    s ++ s.map (weight c + ·)

@[inline] def modulus : Nat := 4611686018427387904
@[inline] def groups : Nat := 2048
@[inline] def slots : Nat := 2097143
def negFrom (t a : Nat) := (t + modulus - a % modulus) % modulus

def first := (sums part1).map (· % modulus)
def second := (sums part2).map (· % modulus)
def third := (sums part3).map (negFrom targetSum)
def fourth := (sums part4).map (negFrom 0)

abbrev Table := Array (List Nat)

/- Every entry is retained, even if two different keys use the same slot. -/
@[inline] def put (n : Nat) (t : Table) (v : Nat) : Table :=
  let i := v % n
  t.set! i (v :: t[i]!)

def bins (ys : List Nat) : Table :=
  ys.foldl (put groups) (Array.replicate groups [])

@[inline] def partners (u : Table) (r x : Nat) :=
  u[(r + groups - x % groups) % groups]!

@[inline] def key (x y : Nat) := (x+y) % modulus

def collect (xs : List Nat) (u : Table) (r : Nat) : Table :=
  xs.foldl (fun t x =>
    (partners u r x).foldl (fun a y => put slots a (key x y)) t)
    (Array.replicate slots [])

def clearList (a : Table) (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys =>
    let v := key x y
    !(a[v % slots]!.contains v) && clearList a x ys

def clearGroup (xs : List Nat) (u : Table) (zs : List Nat) (v : Table) (r : Nat) : Bool :=
  let a := collect xs u r
  zs.all fun z => clearList a z (partners v r z)

/- Four independent, pure checks. The stride is four. -/
def lane (k : Nat) : Bool :=
  let u := bins second
  let v := bins fourth
  (List.range 512).all fun j => clearGroup first u third v (4*j+k)

def check : Bool :=
  let jobs := (List.range 4).map fun k => Task.spawn (fun _ => lane k) Task.Priority.dedicated
  jobs.all fun job => job.get

/- Table correctness. All indices for put are strictly within a table of size n. -/
def Has (n k : Nat) (a : Table) : Prop := k ∈ a[k%n]!

theorem put_spec {n : Nat} (hn : 0 < n) (k v : Nat) (a : Table) (ha : a.size = n) :
    (put n a v).size = n ∧ (Has n k a ∨ v = k → Has n k (put n a v)) := by
  have hi : v % n < a.size := ha.symm ▸ Nat.mod_lt v hn
  have hj : k % n < a.size := ha.symm ▸ Nat.mod_lt k hn
  unfold put Has
  simp only [Array.set!, Array.setIfInBounds, dif_pos hi, Array.size_set]
  constructor
  · exact ha
  · intro h
    rw [getElem!_pos _ _ (by simpa using hj), Array.getElem_set]
    by_cases e : v % n = k % n
    · rw [if_pos e, e]
      exact List.mem_cons.mpr (h.elim Or.inr (fun eq => Or.inl eq.symm))
    · rw [if_neg e, ← getElem!_pos a _ hj]
      exact h.resolve_right (fun eq => e (congrArg (· % n) eq))

theorem fold_spec (n k : Nat) (f : Table → Nat → Table) (p : Nat → Prop)
    (step : ∀ a v, a.size = n →
      (f a v).size = n ∧ (Has n k a ∨ p v → Has n k (f a v)))
    (xs : List Nat) (a : Table) (ha : a.size = n) :
    (xs.foldl f a).size = n ∧
      (Has n k a ∨ (∃ x ∈ xs, p x) → Has n k (xs.foldl f a)) := by
  induction xs generalizing a with
  | nil => exact ⟨ha, fun h => h.resolve_right (by simp)⟩
  | cons x xs ih =>
    obtain ⟨hs, hm⟩ := step a x ha
    obtain ⟨ht, hf⟩ := ih (f a x) hs
    refine ⟨ht, fun h => hf ?_⟩
    rcases h with h | ⟨y, hy, hp⟩
    · exact Or.inl (hm (Or.inl h))
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl (hm (Or.inr hp))
    exact Or.inr ⟨y, hy, hp⟩

theorem partner_mem {y : Nat} {ys : List Nat} (hy : y ∈ ys) (x : Nat) :
    y ∈ partners (bins ys) ((x+y)%groups) x := by
  have h := (fold_spec groups y (put groups) (· = y)
    (fun a v => put_spec (by decide) y v a) ys
    (Array.replicate groups []) Array.size_replicate).2 (Or.inr ⟨y,hy,rfl⟩)
  have e : ((x+y)%groups + groups - x%groups)%groups = y%groups := by
    unfold groups
    omega
  unfold partners
  rw [e]
  exact h

theorem collected {x y : Nat} {xs ys : List Nat} (hx : x ∈ xs) (hy : y ∈ ys) :
    Has slots (key x y) (collect xs (bins ys) ((x+y)%groups)) := by
  let r := (x+y)%groups
  let f := fun (t : Table) (u : Nat) =>
    (partners (bins ys) r u).foldl (fun a v => put slots a (key u v)) t
  have step : ∀ t u, t.size = slots →
      (f t u).size = slots ∧
      (Has slots (key x y) t ∨ u = x → Has slots (key x y) (f t u)) := by
    intro t u ht
    have h := fold_spec slots (key x y) (fun a v => put slots a (key u v))
      (fun v => key u v = key x y)
      (fun a v => put_spec (by decide) (key x y) (key u v) a)
      (partners (bins ys) r u) t ht
    refine ⟨h.1, fun e => h.2 ?_⟩
    rcases e with e | rfl
    · exact Or.inl e
    · exact Or.inr ⟨y, partner_mem hy _, rfl⟩
  exact (fold_spec slots (key x y) f (· = x) step xs
    (Array.replicate slots []) Array.size_replicate).2 (Or.inr ⟨x,hx,rfl⟩)

theorem clear_spec {t : Table} {z w : Nat} {ws : List Nat} (hw : w ∈ ws)
    (hc : clearList t z ws = true) : ¬ Has slots (key z w) t := by
  induction ws with
  | nil => contradiction
  | cons v vs ih =>
    rw [clearList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hw with rfl | hw
    · intro h
      have hn : key z w ∉ t[key z w % slots]! := by simpa using hc.1
      exact hn h
    · exact ih hw hc.2

theorem tasks_sound (f : Nat → Bool) (ks : List Nat)
    (h : ((ks.map fun k => Task.spawn (fun _ => f k) Task.Priority.dedicated).all
      fun job => job.get) = true) {i : Nat} (hi : i ∈ ks) : f i = true := by
  have he := List.all_eq_true.mp h (Task.spawn (fun _ => f i) Task.Priority.dedicated)
    (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact he

theorem all_groups (h : check = true) {r : Nat} (hr : r < groups) :
    clearGroup first (bins second) third (bins fourth) r = true := by
  have hl : lane (r%4) = true :=
    tasks_sound lane (List.range 4) h (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  unfold lane at hl
  have b : r / 4 < 512 := by unfold groups at hr; omega
  have hg := List.all_eq_true.mp hl _ (List.mem_range.mpr b)
  rwa [Nat.div_add_mod] at hg

theorem excluded (h : check = true) {x y z w : Nat}
    (hx : x ∈ first) (hy : y ∈ second) (hz : z ∈ third) (hw : w ∈ fourth) :
    key x y ≠ key z w := by
  intro he
  have he' : (x+y)%groups = (z+w)%groups := by
    have d : groups ∣ modulus := by decide
    simpa only [key, Nat.mod_mod_of_dvd _ d] using congrArg (· % groups) he
  have h1 := all_groups h (Nat.mod_lt (x+y) (by decide : 0 < groups))
  have h2 := List.all_eq_true.mp h1 z hz
  have h3 := partner_mem hw z
  rw [← he'] at h3
  have ht := collected hx hy
  rw [he] at ht
  exact clear_spec h3 h2 ht

theorem collision {a b c d : Nat} (h : a+b+(c+d) = targetSum) :
    key (a%modulus) (b%modulus) = key (negFrom targetSum c) (negFrom 0 d) := by
  rw [← h]
  unfold key negFrom modulus
  omega

/- Transfer from the binary columns to the finite computation. -/
abbrev Bits := String → Nat

def total (q : Bits) (f : Col → Nat) : List Col → Nat
  | [] => 0
  | c :: cs => f c * q c.name + total q f cs

theorem total_append (q : Bits) (f : Col → Nat) (l r : List Col) :
    total q f (l ++ r) = total q f l + total q f r := by
  induction l with
  | nil => simp [total]
  | cons c cs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem total_mem (q : Bits) (hq : ∀ s, q s = 0 ∨ q s = 1) (cs : List Col) :
    total q weight cs ∈ sums cs := by
  induction cs with
  | nil => exact List.Mem.head _
  | cons c cs ih =>
    rw [sums, total, List.mem_append]
    rcases hq c.name with e | e
    · exact Or.inl (by simpa [e])
    · exact Or.inr (List.mem_map.mpr ⟨_, ih, by simp [e]⟩)

theorem no_total (h : check = true) (q : Bits) (hq : ∀ s, q s = 0 ∨ q s = 1) :
    total q weight cols ≠ targetSum := by
  intro ht
  rw [cols, total_append, total_append, total_append] at ht
  apply excluded h _ _ _ _ (collision ht)
  · exact List.mem_map.mpr ⟨_, total_mem q hq part1, rfl⟩
  · exact List.mem_map.mpr ⟨_, total_mem q hq part2, rfl⟩
  · exact List.mem_map.mpr ⟨_, total_mem q hq part3, rfl⟩
  · exact List.mem_map.mpr ⟨_, total_mem q hq part4, rfl⟩

theorem expansion (q : Bits) (cs : List Col) :
    total q weight cs = combine
      (total q Col.a1 cs) (total q Col.a2 cs) (total q Col.a3 cs)
      (total q Col.a4 cs) (total q Col.a5 cs) (total q Col.a6 cs)
      (total q Col.a7 cs) := by
  induction cs with
  | nil => simp [total, combine]
  | cons c cs ih =>
    simp only [total, ih, weight, combine, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    ac_rfl

/- Real-valued assignments. The following lists are definitionally equal
   to the variable and row data in the generated literal model. -/
def oddVar (s : String) : Variable := ⟨s, .continuous, some (0,1), none⟩
def fixedVar (s : String) : Variable := ⟨s, .continuous, some (0,1), some (0,1)⟩
def bitVar (c : Col) : Variable := ⟨c.name, .integer, some (0,1), some (1,1)⟩

def continuousVars := [
  oddVar "x1", fixedVar "x2", oddVar "x3", fixedVar "x4",
  oddVar "x5", fixedVar "x6", oddVar "x7", fixedVar "x8",
  oddVar "x9", fixedVar "x10", oddVar "x11", fixedVar "x12",
  oddVar "x13", fixedVar "x14"]

theorem variables_eq : model.variables = continuousVars ++ cols.map bitVar := by rfl

def entries (f : Col → Nat) (cs : List Col) : Terms :=
  cs.map fun c => (c.name, ((f c : Int),1))

def mkRow (s u v : String) (f : Col → Nat) (n : Nat) : Row :=
  ⟨s, .eq, (n,1), none, (u,(1,1)) :: (v,(1,1)) :: entries f cols⟩

theorem rows_eq : model.rows = [
    mkRow "c1" "x1" "x2" Col.a1 1324, mkRow "c2" "x3" "x4" Col.a2 1554,
    mkRow "c3" "x5" "x6" Col.a3 1429, mkRow "c4" "x7" "x8" Col.a4 1686,
    mkRow "c5" "x9" "x10" Col.a5 1482, mkRow "c6" "x11" "x12" Col.a6 1613,
    mkRow "c7" "x13" "x14" Col.a7 1424] := by rfl

/- Independent arithmetic checks for the subtotals displayed in proof.md
   and for the positive, equal primal and dual numbers. -/
def subTotals (cs : List Col) : List ℚ :=
  [Col.a1, Col.a2, Col.a3, Col.a4, Col.a5, Col.a6, Col.a7].map fun f =>
    qlinear originalQ (entries f cs)

theorem supplied_subtotals :
    [part1, part2, part3, part4].map subTotals =
      [[160,185,177,188,222,211,325], [492,426,422,621,383,521,507],
       [265,456,394,403,410,349,289], [407,487,436,474,467,531,303]] := by
  native_decide

theorem gap_arithmetic :
    0 < candidateValue * dual ∧
    |candidateValue - dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| ≤ 1/10000 := by
  norm_num [candidateValue, dual]

noncomputable section

def bits (x : Val) : Bits := fun s => if x s = 0 then 0 else 1

theorem bits_cases (x : Val) (s : String) : bits x s = 0 ∨ bits x s = 1 := by
  unfold bits
  split <;> simp

theorem bit_cast {x : Val} (hx : Feasible x) (c : Col) (hc : c ∈ cols) :
    x c.name = (bits x c.name : ℝ) := by
  have hv := hx.1 (bitVar c) (by
    rw [variables_eq]
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  obtain ⟨⟨k, hk⟩, hl, hu⟩ := hv
  have lo := hl (0,1) rfl
  have hi := hu (1,1) rfl
  change x c.name = (k : ℝ) at hk
  norm_num [bitVar, scalar, hk] at lo hi
  norm_cast at lo hi
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> norm_num [bits, hk]

theorem linear_entries {x : Val} (hx : Feasible x) (f : Col → Nat)
    (cs : List Col) (hcs : ∀ c ∈ cs, c ∈ cols) :
    linear x (entries f cs) = (total (bits x) f cs : ℝ) := by
  induction cs with
  | nil => simp [total, linear, entries]
  | cons c cs ih =>
    have hi := ih (fun u hu => hcs u (List.mem_cons_of_mem _ hu))
    change scalar ((f c : Int),1) * x c.name + linear x (entries f cs) = _
    rw [hi, bit_cast hx c (hcs c (List.Mem.head _))]
    simp [scalar, total]

theorem odd_lower {x : Val} {s : String} (h : variableOK x (oddVar s)) :
    0 ≤ x s := by
  simpa [oddVar, scalar] using h.2.1 (0,1) rfl

theorem fixed_zero {x : Val} {s : String} (h : variableOK x (fixedVar s)) :
    x s = 0 := by
  apply le_antisymm
  · simpa [fixedVar, scalar] using h.2.2 (0,1) rfl
  · simpa [fixedVar, scalar] using h.2.1 (0,1) rfl

theorem row_total {x : Val} (hx : Feasible x) {s u v : String} {f : Col → Nat} {n : Nat}
    (hr : rowOK x (mkRow s u v f n)) (hu : 0 ≤ x u) (hv : x v = 0) (hs : x u < 1) :
    total (bits x) f cols = n := by
  change scalar (1,1) * x u + (scalar (1,1) * x v + linear x (entries f cols)) =
    scalar ((n : Int),1) at hr
  rw [linear_entries hx f cols (fun _ h => h), hv] at hr
  norm_num [scalar] at hr
  have hl : total (bits x) f cols ≤ n := by
    exact_mod_cast (show (total (bits x) f cols : ℝ) ≤ (n : ℝ) by linarith only [hu, hr])
  have hh : n < total (bits x) f cols + 1 := by
    exact_mod_cast (show (n : ℝ) < (total (bits x) f cols : ℝ) + 1 by linarith only [hs, hr])
  omega

theorem cost (x : Val) :
    objective x =
      x "x1" - x "x2" + x "x3" - x "x4" + x "x5" - x "x6" +
      x "x7" - x "x8" + x "x9" - x "x10" + x "x11" - x "x12" +
      x "x13" - x "x14" := by
  norm_num [objective, model, linear, scalar]
  linarith

theorem bound (h : check = true) : MilpGoal.Statement.Obligation := by
  intro x hx
  rw [objective_value]
  norm_num [candidateValue]
  by_contra! small
  have vars := hx.1
  rw [variables_eq] at vars
  have cont : ∀ v ∈ continuousVars, variableOK x v :=
    fun v hv => vars v (List.mem_append.mpr (Or.inl hv))
  simp only [continuousVars, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at cont
  obtain ⟨l1, e2, l3, e4, l5, e6, l7, e8, l9, e10, l11, e12, l13, e14⟩ := cont
  have rows := hx.2
  rw [rows_eq] at rows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at rows
  obtain ⟨r1,r2,r3,r4,r5,r6,r7⟩ := rows
  have b1 := odd_lower l1
  have b2 := fixed_zero e2
  have b3 := odd_lower l3
  have b4 := fixed_zero e4
  have b5 := odd_lower l5
  have b6 := fixed_zero e6
  have b7 := odd_lower l7
  have b8 := fixed_zero e8
  have b9 := odd_lower l9
  have b10 := fixed_zero e10
  have b11 := odd_lower l11
  have b12 := fixed_zero e12
  have b13 := odd_lower l13
  have b14 := fixed_zero e14
  rw [cost, b2, b4, b6, b8, b10, b12, b14] at small
  have t1 := row_total hx r1 b1 b2 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  have t2 := row_total hx r2 b3 b4 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  have t3 := row_total hx r3 b5 b6 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  have t4 := row_total hx r4 b7 b8 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  have t5 := row_total hx r5 b9 b10 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  have t6 := row_total hx r6 b11 b12 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  have t7 := row_total hx r7 b13 b14 (by
    linarith only [small, b1, b3, b5, b7, b9, b11, b13])
  apply no_total h (bits x) (bits_cases x)
  rw [expansion, t1, t2, t3, t4, t5, t6, t7]
  rfl

end
end MilpProof

set_option maxHeartbeats 0 in
theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  apply MilpProof.bound
  native_decide
