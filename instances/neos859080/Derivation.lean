import Statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Portable MilpGoal.Statement

namespace Neos859080

deriving instance DecidableEq for Direction, Domain, Sense, Variable, Row

-- One-based column indices. Position zero in a vector is unused.
abbrev Col := Fin 41
def cols : List Col := (List.finRange 41).tail

def xname (i : ℕ) := "x" ++ toString i
def cname (i : ℕ) := "c" ++ toString i
def leftX (i : Col) := xname i.val
def rightX (i : Col) := xname (i.val + 40)
def leftY (i : Col) := xname (i.val + 80)
def rightY (i : Col) := xname (i.val + 120)

def variableAt (s : String) (upper : Int) : Variable :=
  ⟨s, .integer, some (0,1), some (upper,1)⟩

def leRow (k : ℕ) (b : Int) (a : Terms) : Row :=
  ⟨cname k, .le, (b,1), none, a⟩

def pairRow (i : Col) := leRow (i.val + 1) 1 [(leftY i, (1,1)), (rightY i, (1,1))]
def linkL (i : Col) := leRow (i.val + 41) 0 [(leftX i, (1,1)), (leftY i, (-10,1))]
def linkR (i : Col) := leRow (i.val + 81) 0 [(rightX i, (1,1)), (rightY i, (-10,1))]

def block (s : List Col) (name : Col → String) (a : Int) : Terms :=
  s.map fun i => (name i, (a,1))
def demand := leRow 1 (-1) (block cols leftX (-1) ++ block cols rightX (-1))

theorem pairData : ∀ i ∈ cols,
    variableAt (leftX i) 10 ∈ model.variables ∧
    variableAt (rightX i) 10 ∈ model.variables ∧
    variableAt (leftY i) 1 ∈ model.variables ∧
    variableAt (rightY i) 1 ∈ model.variables ∧
    pairRow i ∈ model.rows ∧ linkL i ∈ model.rows ∧ linkR i ∈ model.rows := by
  native_decide

theorem demandData : demand ∈ model.rows := by native_decide

-- The nonempty equalities, in pivot order. The number in each pair
-- denotes the original c-row. Each list gives its positive columns.
def supports : List (ℕ × List Col) :=
  [ (122, [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39]),
    (130, [2, 3, 5, 6, 9, 10, 11, 14, 15, 18, 19, 22, 25, 26, 30, 31, 33, 34, 38, 39]),
    (129, [3, 5, 7, 15, 17, 25, 27, 29, 35, 37, 39]),
    (138, [4, 5, 6, 7, 10, 12, 13, 17, 18, 20, 21, 22, 28, 30, 35, 36, 37, 38]),
    (132, [5, 7, 9, 17, 23, 25, 29, 31, 35, 39]),
    (135, [5, 6, 7, 10, 22, 25, 26, 27, 29, 31, 33, 38]),
    (127, [3, 5, 11, 13, 19, 21, 27, 29, 35, 37]),
    (146, [8, 10, 12, 14, 17, 20, 23, 24, 26, 29, 34, 36, 40]),
    (134, [3, 5, 7, 9, 11, 13, 15, 17, 19, 27, 29, 33, 35, 37, 39]),
    (136, [5, 7, 9, 10, 11, 14, 18, 22, 23, 25, 29, 31, 33, 39]),
    (131, [7, 9, 11, 15, 19, 23, 25, 29, 31, 37]),
    (143, [10, 12, 14, 20, 21, 23, 25, 33, 35]),
    (139, [7, 11, 13, 14, 15, 18, 21, 22, 23, 25, 29, 30, 35, 37, 38]),
    (140, [5, 7, 10, 11, 13, 14, 18, 19, 27, 31, 33, 34, 37, 39]),
    (142, [6, 7, 9, 10, 13, 14, 18, 22, 23, 25, 26, 27, 30, 33, 34, 35, 37, 38, 39]),
    (154, [16, 17, 19, 20, 24, 25, 27, 28, 33, 34, 37, 40]),
    (137, [5, 6, 7, 9, 10, 11, 14, 15, 17, 19, 23, 27, 30, 34, 35]),
    (144, [7, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 25, 28, 31, 33, 36]),
    (128, [5, 7, 9, 11, 21, 23, 25, 27, 37, 39]),
    (145, [9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 25, 28, 30, 34, 38, 39]),
    (133, [3, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 39]),
    (147, [9, 14, 17, 21, 22, 23, 25, 26, 27, 28, 30, 35, 36]),
    (148, [10, 11, 14, 17, 19, 20, 21, 22, 25, 26, 28, 31, 33, 35, 36, 38, 39]),
    (151, [13, 19, 20, 23, 24, 28, 29, 33, 40]),
    (150, [12, 13, 14, 15, 17, 18, 19, 20, 23, 26, 28, 29, 31, 33, 36, 37, 39]),
    (149, [11, 12, 15, 17, 21, 23, 26, 29, 34, 35, 38, 39]),
    (152, [14, 19, 20, 21, 22, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 40]),
    (153, [15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 34, 36, 37, 40]),
    (141, [6, 13, 17, 19, 21, 22, 27, 30, 33, 34, 35, 38, 39]),
    (155, [18, 19, 23, 25, 28, 31, 33, 34, 39]),
    (156, [20, 22, 28, 29, 31, 33, 34, 35, 38, 39, 40]),
    (162, [32, 33, 34, 37, 38, 40]),
    (158, [23, 24, 26, 28, 29, 30, 34, 36, 37, 38, 39, 40]),
    (159, [25, 26, 29, 37, 38, 40]),
    (160, [27, 28, 29, 31, 33, 38, 39, 40]),
    (161, [30, 31, 34, 36, 38, 39, 40]),
    (157, [21, 22, 24, 30, 34, 35, 39]),
    (163, [35, 36, 37, 38]),
    (164, [39, 40]) ]

-- Entry zero is padding. Entries 1 through 40 are the numerators.
def num (i : Col) : ℤ :=
  let values : List ℤ :=
    [0, 463606, -831446, 1788526, -1632480, -455082, 710331, 1352169, -1487535,
     -276723, -1708363, 722142, 2150982, -879624, 889661, -1632628, -1694715,
     554223, 257207, 402301, -201236, -656033, 504478, 16594, 1105810,
     -222105, -73103, -83243, 108325, -824842, -104897, 397938, -622663,
     -190201, -307186, -79299, -577878, 65154, 592023, -462873, 462873]
  values[i.val]?.getD 0

def eqRow (r : ℕ × List Col) : Row :=
  let s := cols.filter fun i => decide (i ∈ r.2)
  ⟨cname r.1, .eq, (0,1), none, block s leftX 1 ++ block s rightX (-1)⟩

theorem eqData : ∀ r ∈ supports, eqRow r ∈ model.rows := by native_decide

-- Also check the parts of the stated model unused in the contradiction.
theorem modelDetails :
    model.direction = .min ∧ model.objName = "z" ∧ model.offset = (0,1) ∧
    model.objective = block cols leftX 1 ++ block cols rightX 1 ∧
    model.variables.length = 160 ∧ model.rows.length = 164 ∧
    (model.rows.map fun r => r.coefficients.length).sum = 1280 ∧
    ∀ j ∈ [123, 124, 125, 126], eqRow (j, []) ∈ model.rows := by native_decide

/- Exact row operations. The elimination code only forms rational linear
   combinations. Its soundness does not depend on guessing correct pivots. -/
abbrev Vec := Vector ℚ 41

def indicator (s : List Col) : Vec :=
  Vector.ofFn fun i => if i ∈ s then 1 else 0

def mix (a : ℚ) (u : Vec) (b : ℚ) (v : Vec) : Vec :=
  Vector.ofFn fun i => a * u[i.val] + b * v[i.val]

def scale (a : ℚ) (u : Vec) : Vec := mix a u 0 u
def cancel (i : Col) (p r : Vec) : Vec := mix 1 r (-r[i.val]) p

-- Pending pivot rows and already processed rows are kept separately.
def reduceRows : List Col → List Vec → List Vec → List Vec
  | i :: is, p :: ps, ds =>
    let q := scale (p[i.val])⁻¹ p
    reduceRows is (ps.map (cancel i q)) (q :: ds.map (cancel i q))
  | _, _, ds => ds

def inputRows : List Vec := supports.map fun r => indicator r.2
def reduced : List Vec := (reduceRows cols inputRows []).map (scale 462873)
def relation (i : Col) : Vec :=
  mix 462873 (indicator [i]) (-(num i : ℚ)) (indicator [40])

-- Each complete vector, including its zeros, is compared exactly.
theorem reducedData : ∀ i ∈ cols, i ≠ 40 → relation i ∈ reduced := by
  native_decide

noncomputable def dot (d : Col → ℝ) (u : Vec) : List Col → ℝ
  | [] => 0
  | i :: is => (u[i.val] : ℝ) * d i + dot d u is

theorem dot_mix (d : Col → ℝ) (a : ℚ) (u : Vec) (b : ℚ) (v : Vec) (s : List Col) :
    dot d (mix a u b v) s = (a : ℝ) * dot d u s + (b : ℝ) * dot d v s := by
  induction s with
  | nil => simp [dot]
  | cons i is ih =>
    simp only [dot, ih]
    simp only [mix, Vector.getElem_ofFn, Rat.cast_add, Rat.cast_mul]
    ring

theorem dot_single (d : Col → ℝ) (i : Col) (s : List Col) (hs : s.Nodup) :
    dot d (indicator [i]) s = if i ∈ s then d i else 0 := by
  induction s with
  | nil => simp [dot]
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hs
    rw [dot, ih hjs]
    by_cases e : j = i
    · subst j
      simp [indicator, hj]
    · simp [indicator, e, Ne.symm e]

def Annihilates (d : Col → ℝ) (rows : List Vec) : Prop :=
  ∀ r ∈ rows, dot d r cols = 0

theorem scaled_zero {d : Col → ℝ} {r : Vec} (hr : dot d r cols = 0) (a : ℚ) :
    dot d (scale a r) cols = 0 := by
  simp only [scale, dot_mix, hr, mul_zero, add_zero]

theorem cancel_zero {d : Col → ℝ} {rs : List Vec} (h : Annihilates d rs)
    (i : Col) {p : Vec} (hp : dot d p cols = 0) :
    Annihilates d (rs.map (cancel i p)) := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  simp only [cancel, dot_mix, hp, h t ht, mul_zero, add_zero]

theorem reduce_sound (d : Col → ℝ) (s : List Col) (rs ds : List Vec)
    (hr : Annihilates d rs) (hd : Annihilates d ds) :
    Annihilates d (reduceRows s rs ds) := by
  induction s generalizing rs ds with
  | nil => simpa only [reduceRows] using hd
  | cons i is ih =>
    cases rs with
    | nil => simpa only [reduceRows] using hd
    | cons p ps =>
      obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hr
      have hq := scaled_zero hp (p[i.val])⁻¹
      rw [reduceRows]
      apply ih _ _ (cancel_zero hps i hq)
      exact List.forall_mem_cons.mpr ⟨hq, cancel_zero hd i hq⟩

theorem equations (d : Col → ℝ) (h : Annihilates d inputRows) (i : Col)
    (hi : i ∈ cols) (hne : i ≠ 40) : 462873 * d i = (num i : ℝ) * d 40 := by
  have h0 := reduce_sound d cols inputRows [] h (by intro r hr; simp at hr)
  obtain ⟨r, hr, he⟩ := List.mem_map.mp (reducedData i hi hne)
  have hz := scaled_zero (h0 r hr) 462873
  rw [he, relation, dot_mix, dot_single d i cols (by native_decide),
    dot_single d 40 cols (by native_decide), if_pos hi, if_pos (by native_decide)] at hz
  norm_num at hz
  linarith only [hz]

/- Interpretation of the original equalities. -/
noncomputable def diff (x : Val) (i : Col) : ℝ := x (leftX i) - x (rightX i)

theorem linear_append (x : Val) (a b : Terms) :
    linear x (a ++ b) = linear x a + linear x b := by
  simp only [linear, List.map_append, List.sum_append]

theorem block_cons (x : Val) (i : Col) (is : List Col) (name : Col → String) (a : ℤ) :
    linear x (block (i :: is) name a) = (a : ℝ) * x (name i) + linear x (block is name a) := by
  simp [block, linear, scalar]

theorem dot_indicator (x : Val) (s js : List Col) :
    dot (diff x) (indicator s) js =
      linear x (block (js.filter fun j => decide (j ∈ s)) leftX 1) +
      linear x (block (js.filter fun j => decide (j ∈ s)) rightX (-1)) := by
  induction js with
  | nil => simp [dot, linear, block]
  | cons j js ih =>
    rw [dot, ih]
    by_cases hj : j ∈ s
    · simp [indicator, hj, block_cons, diff]
      ring
    · simp [indicator, hj]

theorem input_sound {x : Val} (h : Feasible x) : Annihilates (diff x) inputRows := by
  intro u hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  have he := h.2 _ (eqData r hr)
  rw [dot_indicator]
  simpa only [eqRow, rowOK, linear_append, scalar, Int.cast_zero, zero_div] using he

theorem column_facts {x : Val} {s : String} {u : ℤ}
    (h : variableOK x (variableAt s u)) :
    (∃ k : ℤ, x s = (k : ℝ)) ∧ 0 ≤ x s ∧ x s ≤ (u : ℝ) := by
  have lo := h.2.1 (0,1) rfl
  have hi := h.2.2 (u,1) rfl
  exact ⟨h.1, by simpa [variableAt, scalar] using lo, by simpa [variableAt, scalar] using hi⟩

theorem diff_facts {x : Val} (h : Feasible x) (i : Col) (hi : i ∈ cols) :
    (∃ k : ℤ, diff x i = (k : ℝ)) ∧ -10 ≤ diff x i ∧ diff x i ≤ 10 := by
  obtain ⟨hl, hr, _⟩ := pairData i hi
  obtain ⟨⟨k, hk⟩, l₁, u₁⟩ := column_facts (h.1 _ hl)
  obtain ⟨⟨m, hm⟩, l₂, u₂⟩ := column_facts (h.1 _ hr)
  norm_num at u₁ u₂
  unfold diff
  refine ⟨⟨k-m, by rw [Int.cast_sub, hk, hm]⟩, ?_, ?_⟩ <;> linarith

-- Coordinate 23 is integral and has absolute value strictly below one.
theorem last_zero {x : Val} (h : Feasible x) (ha : Annihilates (diff x) inputRows) :
    diff x 40 = 0 := by
  obtain ⟨⟨k, hk⟩, _⟩ := diff_facts h 23 (by native_decide)
  obtain ⟨_, lo, hi⟩ := diff_facts h 40 (by native_decide)
  have e := equations (diff x) ha 23 (by native_decide) (by native_decide)
  have hn : num 23 = 16594 := by native_decide
  rw [hn, hk] at e
  norm_num at e
  have kl : (-1 : ℝ) < (k : ℝ) := by linarith only [lo, e]
  have ku : (k : ℝ) < (1 : ℝ) := by linarith only [hi, e]
  have kl' : (-1 : ℤ) < k := by exact_mod_cast kl
  have ku' : k < (1 : ℤ) := by exact_mod_cast ku
  have kz : k = 0 := by omega
  rw [kz, Int.cast_zero] at e
  linarith only [e]

theorem all_equal {x : Val} (h : Feasible x) (i : Col) (hi : i ∈ cols) :
    x (leftX i) = x (rightX i) := by
  have ha := input_sound h
  have hz := last_zero h ha
  apply sub_eq_zero.mp
  change diff x i = 0
  by_cases e : i = 40
  · exact e.symm ▸ hz
  · have he := equations (diff x) ha i hi e
    rw [hz, mul_zero] at he
    linarith only [he]

-- c(i+1), c(i+41), c(i+81) and the column bounds exclude a positive equal pair.
theorem pair_zero {x : Val} (h : Feasible x) (i : Col) (hi : i ∈ cols) :
    x (leftX i) = 0 ∧ x (rightX i) = 0 := by
  obtain ⟨hl, hr, hy, hz, hp, ha, hb⟩ := pairData i hi
  have ll := (column_facts (h.1 _ hl)).2.1
  have lr := (column_facts (h.1 _ hr)).2.1
  obtain ⟨a, ea⟩ := (column_facts (h.1 _ hy)).1
  obtain ⟨b, eb⟩ := (column_facts (h.1 _ hz)).1
  have p := h.2 _ hp
  have u := h.2 _ ha
  have v := h.2 _ hb
  norm_num [rowOK, pairRow, linkL, linkR, leRow, linear, scalar] at p u v
  rw [ea, eb] at p
  rw [ea] at u
  rw [eb] at v
  have hab : a + b ≤ 1 := by exact_mod_cast p
  have eq := all_equal h i hi
  have casesAB : a ≤ 0 ∨ b ≤ 0 := by omega
  rcases casesAB with ha' | hb'
  · have hle : (a : ℝ) ≤ 0 := by exact_mod_cast ha'
    constructor <;> linarith only [hle, u, eq, ll, lr]
  · have hle : (b : ℝ) ≤ 0 := by exact_mod_cast hb'
    constructor <;> linarith only [hle, v, eq, ll, lr]

theorem block_zero (x : Val) (s : List Col) (name : Col → String)
    (h : ∀ i ∈ s, x (name i) = 0) : linear x (block s name (-1)) = 0 := by
  induction s with
  | nil => simp [linear, block]
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.forall_mem_cons.mp h
    rw [block_cons, hi, ih his, mul_zero, add_zero]

end Neos859080

open Neos859080

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  rintro ⟨x, h⟩
  have hl := block_zero x cols leftX (fun i hi => (pair_zero h i hi).1)
  have hr := block_zero x cols rightX (fun i hi => (pair_zero h i hi).2)
  have hc := h.2 _ demandData
  norm_num [demand, leRow, rowOK, linear_append, hl, hr, scalar] at hc
