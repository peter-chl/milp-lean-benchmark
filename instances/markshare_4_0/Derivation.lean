import Statement

open Portable
open MilpGoal.Statement

namespace MilpProof

/-- Also parse in dense mode to check that all 34 names were explicitly supplied.
    The last two lists give the contributions of the integer columns and the full
    activities, respectively, in the original row order. -/
theorem supplied_details :
    Source.parseSolution Source.supplied (model.variables.map Variable.name) false =
      some (some (1, 1), Source.nonzero) ∧
    (model.variables.map fun v => originalQ v.name) =
      [0,0,1,0,
       1,1,1,0,0,1,1,1,0,0, 0,0,1,1,1,1,0,0,0,0, 1,0,1,0,0,1,1,0,0,0] ∧
    (model.rows.map fun r => qlinear originalQ r.coefficients.tail) =
      [786,759,887,649] ∧
    (model.rows.map fun r => qlinear originalQ r.coefficients) =
      [786,759,888,649] := by
  native_decide

-- Entries are in the order C1_, C2_, C3_, C4_.  The names are MPS names.
abbrev Quad := ℤ × ℤ × ℤ × ℤ
abbrev Col := String × Quad

def firstHalf : List Col :=
  [("x1", (17, 93, 46, 2)),
   ("x2", (75, 44, 63, 77)),
   ("x3", (9, 79, 13, 73)),
   ("x4", (87, 12, 97, 59)),
   ("x5", (58, 8, 14, 43)),
   ("x6", (79, 95, 45, 64)),
   ("x7", (69, 2, 32, 75)),
   ("x8", (37, 15, 96, 6)),
   ("x9", (88, 38, 36, 5)),
   ("x10", (75, 15, 40, 78)),
   ("x11", (45, 53, 10, 71)),
   ("x12", (35, 88, 96, 12)),
   ("x13", (73, 43, 99, 30)),
   ("x14", (26, 26, 58, 7)),
   ("x15", (39, 31, 87, 69))]

def secondHalf : List Col :=
  [("x16", (78, 77, 15, 36)),
   ("x17", (85, 10, 91, 73)),
   ("x18", (58, 77, 65, 19)),
   ("x19", (72, 71, 6, 15)),
   ("x20", (8, 22, 96, 16)),
   ("x21", (46, 76, 97, 84)),
   ("x22", (11, 41, 79, 55)),
   ("x23", (55, 65, 81, 32)),
   ("x24", (39, 93, 57, 53)),
   ("x25", (57, 50, 28, 43)),
   ("x26", (96, 69, 97, 21)),
   ("x27", (87, 44, 58, 73)),
   ("x28", (16, 61, 44, 0)),
   ("x29", (27, 58, 37, 59)),
   ("x30", (26, 63, 93, 48))]

def cols := firstHalf ++ secondHalf
def rhs : Quad := (786, 759, 888, 649)
def origin : Quad := (0, 0, 0, 0)
def plus (a b : Quad) : Quad :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def complement (b : Quad) : Quad :=
  (rhs.1 - b.1, rhs.2.1 - b.2.1, rhs.2.2.1 - b.2.2.1, rhs.2.2.2 - b.2.2.2)

/-- Exhaustive list of sums, with the first column omitted and then included. -/
def sums : List Col → List Quad
  | [] => [origin]
  | c :: cs =>
    let rest := sums cs
    rest ++ rest.map (plus c.2)

theorem sizes : (sums firstHalf).length = 32768 ∧ (sums secondHalf).length = 32768 := by
  native_decide

/-- Check full signed four-tuples, with exact equality on hash hits. -/
def separate : Bool :=
  let seen := Std.HashSet.ofList (sums firstHalf)
  (sums secondHalf).all fun b => !(seen.contains (complement b))

theorem separation : separate = true := by native_decide

theorem no_pair {a b : Quad} (ha : a ∈ sums firstHalf) (hb : b ∈ sums secondHalf) :
    plus a b ≠ rhs := by
  intro h
  have eq : a = complement b := by
    exact Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst h))
      (Prod.ext (eq_sub_of_add_eq (congrArg (fun z => z.2.1) h))
        (Prod.ext (eq_sub_of_add_eq (congrArg (fun z => z.2.2.1) h))
          (eq_sub_of_add_eq (congrArg (fun z => z.2.2.2) h))))
  have checked := separation
  unfold separate at checked
  have miss := List.all_eq_true.mp checked b hb
  rw [Std.HashSet.contains_ofList, ← eq, List.contains_iff_mem.mpr ha] at miss
  exact Bool.false_ne_true miss

noncomputable def selected (x : Val) : List Col → Quad
  | [] => origin
  | c :: cs => if x c.1 = 1 then plus c.2 (selected x cs) else selected x cs

theorem selected_mem (x : Val) (cs : List Col) : selected x cs ∈ sums cs := by
  induction cs with
  | nil => exact List.mem_cons_self
  | cons c cs ih =>
    rw [selected, sums]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem ih))
    · exact List.mem_append.mpr (.inl ih)

theorem selected_append (x : Val) (l r : List Col) :
    selected x (l ++ r) = plus (selected x l) (selected x r) := by
  induction l with
  | nil => simp [selected, origin, plus]
  | cons c cs ih =>
    rw [List.cons_append, selected, selected, ih]
    split
    · simp only [plus, add_assoc]
    · rfl

theorem cannot_fill (x : Val) : selected x cols ≠ rhs := by
  rw [cols, selected_append]
  exact no_pair (selected_mem x firstHalf) (selected_mem x secondHalf)

-- Recover variable domains and lower bounds from the literal model.
def binaryVar (c : Col) : Variable := ⟨c.1, .integer, some (0,1), some (1,1)⟩
def contVar (s : String) : Variable := ⟨s, .continuous, some (0,1), none⟩

theorem variables_eq : model.variables =
    [contVar "s1", contVar "s2", contVar "s3", contVar "s4"] ++ cols.map binaryVar := by
  rfl

def Bits (x : Val) (cs : List Col) : Prop :=
  ∀ c ∈ cs, x c.1 = 0 ∨ x c.1 = 1

theorem bits_of_feasible {x : Val} (hx : Feasible x) : Bits x cols := by
  intro c hc
  have hv := hx.1 (binaryVar c) (by
    rw [variables_eq]
    exact List.mem_append.mpr (.inr (List.mem_map_of_mem hc)))
  change (∃ k : ℤ, x c.1 = (k : ℝ)) ∧
      (∀ q ∈ some (0,1), scalar q ≤ x c.1) ∧
      (∀ q ∈ some (1,1), x c.1 ≤ scalar q) at hv
  obtain ⟨⟨k,hk⟩,lo,hi⟩ := hv
  have hl : 0 ≤ x c.1 := by simpa [scalar] using lo (0,1) rfl
  have hu : x c.1 ≤ 1 := by simpa [scalar] using hi (1,1) rfl
  rw [hk] at hl hu ⊢
  rcases le_or_gt k 0 with h | h
  · exact Or.inl (le_antisymm (Int.cast_nonpos.mpr h) hl)
  · exact Or.inr (le_antisymm hu (Int.cast_one_le_of_pos h))

theorem continuous_lb {x : Val} (hx : Feasible x) (s : String)
    (hs : contVar s ∈ model.variables) : 0 ≤ x s := by
  have h := (hx.1 _ hs).2.1 (0,1) rfl
  simpa [contVar, scalar] using h

-- Form one coordinate's sparse row. In particular C4_ has no x28 entry.
def terms (p : Quad → ℤ) : List Col → Terms
  | [] => []
  | c :: cs => if p c.2 = 0 then terms p cs else (c.1, (p c.2, 1)) :: terms p cs

theorem linear_cons (x : Val) (s : String) (a : ℤ) (ts : Terms) :
    linear x ((s,(a,1)) :: ts) = (a : ℝ) * x s + linear x ts := by
  simp [linear, scalar]

theorem eval_terms (x : Val) (p : Quad → ℤ)
    (p0 : p origin = 0) (pa : ∀ a b, p (plus a b) = p a + p b)
    (cs : List Col) (hb : Bits x cs) :
    linear x (terms p cs) = (p (selected x cs) : ℝ) := by
  induction cs with
  | nil => simp [terms, selected, p0, linear]
  | cons c cs ih =>
    have tail := ih (fun d hd => hb d (List.mem_cons_of_mem c hd))
    rcases hb c List.mem_cons_self with h | h
    · by_cases hz : p c.2 = 0 <;> simp [terms, hz, linear_cons, tail, selected, h]
    · by_cases hz : p c.2 = 0 <;> simp [terms, hz, linear_cons, tail, selected, h, pa]

def equation (name s : String) (b : ℤ) (p : Quad → ℤ) : Row :=
  ⟨name, .eq, (b,1), none, (s,(1,1)) :: terms p cols⟩

-- Definitional equalities check the complete ordered coefficient lists.
theorem row1 : C1_ = equation "C1_" "s1" 786 (fun a => a.1) := by rfl
theorem row2 : C2_ = equation "C2_" "s2" 759 (fun a => a.2.1) := by rfl
theorem row3 : C3_ = equation "C3_" "s3" 888 (fun a => a.2.2.1) := by rfl
theorem row4 : C4_ = equation "C4_" "s4" 649 (fun a => a.2.2.2) := by rfl

/-- A real s in [0,1) that is the difference of integers must vanish. -/
theorem fill_row {x : Val} (hb : Bits x cols) {name s : String} {b : ℤ} {p : Quad → ℤ}
    (hr : rowOK x (equation name s b p))
    (p0 : p origin = 0) (pa : ∀ a d, p (plus a d) = p a + p d)
    (lo : 0 ≤ x s) (hi : x s < 1) :
    x s = 0 ∧ p (selected x cols) = b := by
  change linear x ((s,(1,1)) :: terms p cols) = scalar (b,1) at hr
  rw [linear_cons, Int.cast_one, one_mul, eval_terms x p p0 pa cols hb] at hr
  have diff : x s = ((b - p (selected x cols) : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    apply eq_sub_of_add_eq
    simpa [scalar] using hr
  rw [diff] at lo hi ⊢
  have hz : b - p (selected x cols) = 0 := by
    apply le_antisymm _ (Int.cast_nonneg.mp lo)
    exact le_of_not_gt fun h => (not_le_of_gt hi) (Int.cast_one_le_of_pos h)
  exact ⟨by rw [hz, Int.cast_zero], (sub_eq_zero.mp hz).symm⟩

theorem obj_eq (x : Val) :
    objective x = x "s1" + (x "s2" + (x "s3" + x "s4")) := by
  change scalar (0,1) + linear x
    [("s1",(1,1)),("s2",(1,1)),("s3",(1,1)),("s4",(1,1))] = _
  simp [scalar, linear]

theorem small_terms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < 1) :
    a < 1 ∧ b < 1 :=
  ⟨lt_of_le_of_lt (le_add_of_nonneg_right hb) h, lt_of_le_of_lt (le_add_of_nonneg_left ha) h⟩

theorem bound (x : Val) (hx : Feasible x) : 1 ≤ objective x := by
  apply le_of_not_gt
  intro h
  rw [obj_eq] at h
  have l1 := continuous_lb hx "s1" List.mem_cons_self
  have l2 := continuous_lb hx "s2" (List.mem_cons_of_mem _ List.mem_cons_self)
  have l3 := continuous_lb hx "s3"
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have l4 := continuous_lb hx "s4"
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨u1,h234⟩ := small_terms l1 (add_nonneg l2 (add_nonneg l3 l4)) h
  obtain ⟨u2,h34⟩ := small_terms l2 (add_nonneg l3 l4) h234
  obtain ⟨u3,u4⟩ := small_terms l3 l4 h34
  have h1 := hx.2 C1_ List.mem_cons_self
  have h2 := hx.2 C2_ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := hx.2 C3_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h4 := hx.2 C4_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [row1] at h1
  rw [row2] at h2
  rw [row3] at h3
  rw [row4] at h4
  have bits := bits_of_feasible hx
  have e1 := (fill_row bits h1 rfl (fun _ _ => rfl) l1 u1).2
  have e2 := (fill_row bits h2 rfl (fun _ _ => rfl) l2 u2).2
  have e3 := (fill_row bits h3 rfl (fun _ _ => rfl) l3 u3).2
  have e4 := (fill_row bits h4 rfl (fun _ _ => rfl) l4 u4).2
  exact cannot_fill x (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4)))

end MilpProof

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x hx
  rw [objective_value, candidateValue, Rat.cast_one]
  exact MilpProof.bound x hx

/-- Evaluate the positive-product branch of the SCIP formula for the actual
    candidate and the universally proved lower bound. -/
theorem MilpProof.gaps :
    Feasible solution ∧ objective solution = 1 ∧ (dual : ℝ) = 1 ∧
    (∀ x, Feasible x → (dual : ℝ) ≤ objective x) ∧
    (let P := objective solution
     let D : ℝ := dual
     0 < P * D ∧ |P - D| = 0 ∧ |P - D| / min |P| |D| = 0 ∧
       |P - D| / min |P| |D| ≤ 1 / 10000) := by
  have hp : objective solution = 1 := by rw [objective_value, candidateValue, Rat.cast_one]
  have hd : (dual : ℝ) = 1 := by rw [dual, Rat.cast_one]
  refine ⟨feasible_solution, hp, hd, ?_, ?_⟩
  · rw [hd]
    exact MilpProof.bound
  · simp only [hp, hd, mul_one, sub_self, abs_zero, zero_div]
    refine ⟨zero_lt_one, trivial, trivial, div_nonneg zero_le_one ?_⟩
    exact_mod_cast (show 0 ≤ (10000 : ℕ) by decide)
