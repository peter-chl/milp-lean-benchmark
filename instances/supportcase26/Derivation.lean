import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Portable MilpGoal.Statement

namespace Support26

deriving instance DecidableEq for Domain, Sense, Variable, Row

structure Col where
  idx : Nat
  name : String
  rhs : Scalar
  deriving DecidableEq

def cn (i : Nat) := "c" ++ toString i

def pairIndex (a b : Col) := a.idx * 22 + (b.idx - 18)
def bn (a b : Col) := "B" ++ toString (40 + pairIndex a b) ++ "(2)"

def leftCols : List Col := [
  ⟨0, "C0(46)", (22335700982337219, 5000000000000000)⟩,
  ⟨1, "C1(47)", (6212861338662389, 1000000000000000)⟩,
  ⟨2, "C2(47)", (7958575580342039, 1000000000000000)⟩,
  ⟨3, "C3(47)", (6065171031063219, 625000000000000)⟩,
  ⟨4, "C4(47)", (228862367937387, 20000000000000)⟩,
  ⟨5, "C5(47)", (1807014264914401, 100000000000000)⟩,
  ⟨6, "C6(47)", (21632285210455851, 1000000000000000)⟩,
  ⟨7, "C7(47)", (23429543901538949, 1000000000000000)⟩,
  ⟨8, "C8(47)", (30191503842725691, 1000000000000000)⟩,
  ⟨9, "C9(47)", (41000994560430073, 1000000000000000)⟩,
  ⟨10, "C10(47)", (21677059063842801, 500000000000000)⟩,
  ⟨11, "C11(47)", (23482491963218731, 500000000000000)⟩,
  ⟨12, "C12(47)", (25075529257959399, 500000000000000)⟩,
  ⟨13, "C13(47)", (52519488213678969, 1000000000000000)⟩,
  ⟨14, "C14(47)", (6902057209355581, 125000000000000)⟩,
  ⟨15, "C15(47)", (58003095311575997, 1000000000000000)⟩,
  ⟨16, "C16(47)", (30329393419076439, 500000000000000)⟩,
  ⟨17, "C17(46)", (31244289047233739, 500000000000000)⟩]

def rightCols : List Col := [
  ⟨18, "C18(38)", (13394244089000279, 25000000000000000)⟩,
  ⟨19, "C19(39)", (5801532453560867, 2500000000000000)⟩,
  ⟨20, "C20(39)", (41041481174214987, 10000000000000000)⟩,
  ⟨21, "C21(39)", (58961286087221971, 10000000000000000)⟩,
  ⟨22, "C22(39)", (1065767549678511, 100000000000000)⟩,
  ⟨23, "C23(39)", (12449151189249701, 1000000000000000)⟩,
  ⟨24, "C24(39)", (14240626881714309, 1000000000000000)⟩,
  ⟨25, "C25(39)", (200401282177237, 12500000000000)⟩,
  ⟨26, "C26(39)", (18108808713448489, 1000000000000000)⟩,
  ⟨27, "C27(39)", (24023891394023639, 1000000000000000)⟩,
  ⟨28, "C28(39)", (32374917559452641, 1000000000000000)⟩,
  ⟨29, "C29(39)", (35269401037454443, 1000000000000000)⟩,
  ⟨30, "C30(39)", (37066786493253367, 1000000000000000)⟩,
  ⟨31, "C31(39)", (39522133144453669, 1000000000000000)⟩,
  ⟨32, "C32(39)", (42758990006681181, 1000000000000000)⟩,
  ⟨33, "C33(39)", (45750848180563871, 1000000000000000)⟩,
  ⟨34, "C34(39)", (48869081054279107, 1000000000000000)⟩,
  ⟨35, "C35(39)", (25804187610557591, 500000000000000)⟩,
  ⟨36, "C36(39)", (1721449272590851, 31250000000000)⟩,
  ⟨37, "C37(39)", (56905364415697157, 1000000000000000)⟩,
  ⟨38, "C38(39)", (61330612307121577, 1000000000000000)⟩,
  ⟨39, "C39(38)", (15810695588568933, 250000000000000)⟩]

def unitTerm (a : Col) : String × Scalar := (a.name, (1,1))

def floorRow (a : Col) : Row :=
  ⟨cn a.idx, .ge, a.rhs, none, [unitTerm a]⟩

def stepRow (a b : Col) : Row :=
  ⟨cn ((if a.idx < 18 then 40 else 39) + a.idx), .ge, (2,1), none,
   [(a.name,(-1,1)), unitTerm b]⟩

def chainRows : List Col → List Row
  | a :: b :: t => stepRow a b :: chainRows (b :: t)
  | _ => []

def bitCol (a b : Col) : Variable :=
  ⟨bn a b, .integer, some (0,1), some (1,1)⟩

def firstRhs : Scalar := (-99958768943743817,10000000000000)
def secondRhs : Scalar := (20615528128088303,5000000000000000)

def firstRow (a b : Col) : Row :=
  ⟨cn (78 + pairIndex a b), .ge, firstRhs, none,
   [(a.name,(-1,1)), unitTerm b, (bn a b,(-10000,1))]⟩

def secondRow (a b : Col) : Row :=
  ⟨cn (474 + pairIndex a b), .ge, secondRhs, none,
   [unitTerm a, (b.name,(-1,1)), (bn a b,(10000,1))]⟩

def pairs {α : Type} (f : Col → Col → α) :=
  leftCols.flatMap (fun a => rightCols.map (f a))

def allCols := leftCols ++ rightCols

def contCol (a : Col) : Variable := ⟨a.name, .continuous, some (0,1), none⟩

-- Check the complete, ordered records including every string, range and coefficient.
theorem records :
    model.variables = allCols.map contCol ++ pairs bitCol ∧
    model.rows = allCols.map floorRow ++ chainRows leftCols ++ chainRows rightCols ++
      pairs firstRow ++ pairs secondRow ∧
    model.offset = (0,1) ∧ model.objective = allCols.map unitTerm ∧
    model.objName = "OBJ" := by native_decide

-- Diagnostics at the supplied lookup, with integer distance kept separate.
def intResidual (v : Variable) : ℚ :=
  match v.domain with
  | .continuous => 0
  | .integer => |originalQ v.name - (nearestInteger (originalQ v.name) : ℚ)|

def deficit (r : Row) : ℚ := qscalar r.rhs - qlinear originalQ r.coefficients

def headerQ : ℚ := 1745123813 / 1000000
def largest : ℚ := 7694589 / 5000000000000000

theorem diagnostics :
    Source.parseSolution Source.supplied (model.variables.map Variable.name) false =
      some (some (1745123813,1000000), Source.nonzero) ∧
    model.variables.length = 436 ∧ model.rows.length = 870 ∧
    (∀ v ∈ model.variables,
      (∀ l ∈ v.lower, qscalar l ≤ originalQ v.name) ∧
      (∀ u ∈ v.upper, originalQ v.name ≤ qscalar u)) ∧
    (model.variables.map fun v => (v.name, intResidual v)).filter (fun p => 0 < p.2) =
      [("B43(2)", largest)] ∧
    originalQ "B43(2)" = largest ∧
    (model.rows.map fun r => (r.name, deficit r)).filter (fun p => 0 < p.2) =
      [("c38", 121577/1000000000000000), ("c477", 198303/5000000000000000)] ∧
    (∀ r ∈ model.rows, deficit r < largest) ∧ 0 < largest ∧ largest ≤ tolerance ∧
    candidateValue - headerQ = 9/625000000 ∧ candidateValue = 17451238130144/10000000000 := by
  native_decide

-- A compact printing of the vector for the accompanying mathematical proof.
-- This equality check only reads originalQ. No new vector is used in the MILP goal.
def printedC (i : Nat) : ℚ :=
  if i < 8 then 1065886/100000 + 2 * (i : ℚ)
  else if i < 18 then 67453717933/1000000000 + 2 * ((i - 8 : Nat) : ℚ)
  else if i < 22 then 5357697636/10000000000 + 2 * ((i - 18 : Nat) : ℚ)
  else if i < 38 then 28781965626/1000000000 + 2 * ((i - 22 : Nat) : ℚ)
  else 61330612307/1000000000 + 2 * ((i - 38 : Nat) : ℚ)

def printedB (a b : Col) : ℚ :=
  if pairIndex a b = 3 then largest
  else if a.idx < 8 ∧ b.idx ≥ 22 then 1 else 0

theorem transcription :
    (∀ a ∈ allCols, originalQ a.name = printedC a.idx) ∧
    (∀ a ∈ leftCols, ∀ b ∈ rightCols, originalQ (bn a b) = printedB a b) ∧
    qlinear originalQ [("C0(46)",(1,1)), ("C21(39)",(-1,1)), ("B43(2)",(10000,1))] =
      2061552812789/500000000000 ∧
    originalQ "C38(39)" = 61330612307/1000000000 := by native_decide

/- The two directional constants are kept distinct. -/
def gapL : ℚ := qscalar firstRhs + 10000
def gapR : ℚ := qscalar secondRhs

theorem gaps : 2 ≤ gapL ∧ 2 ≤ gapR ∧
    gapL = 41231056256183/10000000000000 ∧
    gapR = 20615528128088303/5000000000000000 := by native_decide

def Apart (x : Val) (l r : List Col) : Prop :=
  ∀ a ∈ l, ∀ b ∈ r,
    x a.name + (gapL : ℝ) ≤ x b.name ∨ x b.name + (gapR : ℝ) ≤ x a.name

theorem binary {x : Val} {a b : Col} (h : variableOK x (bitCol a b)) :
    x (bn a b) = 0 ∨ x (bn a b) = 1 := by
  obtain ⟨hi,hl,hu⟩ := h
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x (bn a b) = (k : ℝ) := hi
  have h0 := hl (0,1) rfl
  have h1 := hu (1,1) rfl
  norm_num [bitCol, scalar, hk] at h0 h1
  have kz : 0 ≤ k := by exact_mod_cast h0
  have ko : k ≤ 1 := by exact_mod_cast h1
  have casesK : k = 0 ∨ k = 1 := by omega
  rcases casesK with e | e <;> simp [hk,e]

theorem cross {x : Val} {a b : Col} (bit : variableOK x (bitCol a b))
    (h1 : rowOK x (firstRow a b)) (h2 : rowOK x (secondRow a b)) :
    x a.name + (gapL : ℝ) ≤ x b.name ∨ x b.name + (gapR : ℝ) ≤ x a.name := by
  change scalar firstRhs ≤ linear x
    [(a.name,(-1,1)), unitTerm b, (bn a b,(-10000,1))] at h1
  change scalar secondRhs ≤ linear x
    [unitTerm a, (b.name,(-1,1)), (bn a b,(10000,1))] at h2
  have gl : (gapL : ℝ) = scalar firstRhs + 10000 := by
    simp [gapL,castScalar]
  have gr : (gapR : ℝ) = scalar secondRhs := (castScalar _).symm
  rw [gl,gr]
  rcases binary bit with hb | hb
  · right
    norm_num [linear, unitTerm, scalar, hb] at h2 ⊢
    linarith only [h2]
  · left
    norm_num [linear, unitTerm, scalar, hb] at h1 ⊢
    linarith only [h1]

theorem memPairs {α : Type} (f : Col → Col → α) {a b : Col}
    (ha : a ∈ leftCols) (hb : b ∈ rightCols) : f a b ∈ pairs f :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem apart_of_feasible {x : Val} (h : Feasible x) : Apart x leftCols rightCols := by
  intro a ha b hb
  apply cross
  · apply h.1
    rw [records.1]
    exact List.mem_append_right _ (memPairs bitCol ha hb)
  · apply h.2
    rw [records.2.1]
    exact List.mem_append_left _ (List.mem_append_right _ (memPairs firstRow ha hb))
  · apply h.2
    rw [records.2.1]
    exact List.mem_append_right _ (memPairs secondRow ha hb)

def Head (x : Val) (s : ℝ) : List Col → Prop
  | [] => True
  | a :: _ => s ≤ x a.name

def Chain (x : Val) : List Col → Prop
  | [] => True
  | a :: l => scalar a.rhs ≤ x a.name ∧ Head x (x a.name + 2) l ∧ Chain x l

theorem chain_of_rows {x : Val} (l : List Col)
    (h0 : ∀ a ∈ l, rowOK x (floorRow a))
    (hs : ∀ t ∈ chainRows l, rowOK x t) : Chain x l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have ha := h0 a (List.mem_cons_self ..)
    norm_num [rowOK, floorRow, linear, unitTerm, scalar] at ha
    refine ⟨by simpa [scalar] using ha, ?_, ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb)) ?_⟩
    · cases l with
      | nil => trivial
      | cons b t =>
        have h := hs (stepRow a b) (by rw [chainRows]; exact List.mem_cons_self ..)
        norm_num [rowOK, stepRow, linear, unitTerm, scalar] at h
        change x a.name + 2 ≤ x b.name
        linarith only [h]
    · intro t ht
      apply hs
      cases l with
      | nil => exact ht
      | cons b s => rw [chainRows]; exact List.mem_cons_of_mem _ ht

structure State (x : Val) (l r : List Col) (p q : ℚ) : Prop where
  cl : Chain x l
  cr : Chain x r
  sep : Apart x l r
  hl : Head x (p : ℝ) l
  hr : Head x (q : ℝ) r

theorem initial {x : Val} (h : Feasible x) : State x leftCols rightCols 0 0 := by
  have floors (a : Col) (ha : a ∈ allCols) := h.2 (floorRow a) (by
    rw [records.2.1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)))))
  have nonneg (a : Col) (ha : a ∈ allCols) : ((0 : ℚ) : ℝ) ≤ x a.name := by
    have hv := h.1 (contCol a) (by
      rw [records.1]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    simpa [contCol,scalar] using hv.2.1 (0,1) rfl
  have head0 (l : List Col) (hl : ∀ a ∈ l, a ∈ allCols) : Head x ((0 : ℚ) : ℝ) l := by
    cases l with
    | nil => trivial
    | cons a t => exact nonneg a (hl a (List.mem_cons_self ..))
  have ml (a : Col) (ha : a ∈ leftCols) : a ∈ allCols := List.mem_append_left _ ha
  have mr (a : Col) (ha : a ∈ rightCols) : a ∈ allCols := List.mem_append_right _ ha
  refine ⟨chain_of_rows _ (fun a ha => floors a (ml a ha)) ?_,
    chain_of_rows _ (fun a ha => floors a (mr a ha)) ?_, apart_of_feasible h,
    head0 _ ml,head0 _ mr⟩
  · intro t ht
    apply h.2
    rw [records.2.1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ht)))
  · intro t ht
    apply h.2
    rw [records.2.1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))

/- Remove one head, retaining lower bounds for both new heads. -/
def low (p : ℚ) (a : Col) := max p (qscalar a.rhs)

theorem Head.weaken {x : Val} {l : List Col} {s t : ℝ}
    (ht : Head x t l) (hst : s ≤ t) : Head x s l := by
  cases l with
  | nil => trivial
  | cons a as => exact le_trans hst ht

theorem low_le {x : Val} {a : Col} {l : List Col} {p : ℚ}
    (h : Chain x (a :: l)) (hp : Head x (p : ℝ) (a :: l)) :
    (low p a : ℝ) ≤ x a.name := by
  rw [low, Rat.cast_max, ← castScalar]
  exact max_le hp h.1

theorem removeLeft {x : Val} {a : Col} {l r : List Col} {p q : ℚ}
    (h : State x (a :: l) r p q) (he : Head x (x a.name + (gapL : ℝ)) r) :
    (low p a : ℝ) ≤ x a.name ∧ State x l r (low p a + 2) (low p a + gapL) := by
  have hl := low_le h.cl h.hl
  refine ⟨hl,h.cl.2.2,h.cr,?_,Head.weaken h.cl.2.1 ?_,Head.weaken he ?_⟩
  · intro c hc b hb
    exact h.sep c (List.mem_cons_of_mem _ hc) b hb
  · push_cast
    exact add_le_add_right hl _
  · rw [Rat.cast_add]
    exact add_le_add_right hl _

theorem removeRight {x : Val} {b : Col} {l r : List Col} {p q : ℚ}
    (h : State x l (b :: r) p q) (he : Head x (x b.name + (gapR : ℝ)) l) :
    (low q b : ℝ) ≤ x b.name ∧ State x l r (low q b + gapR) (low q b + 2) := by
  have hr := low_le h.cr h.hr
  refine ⟨hr,h.cl,h.cr.2.2,?_,Head.weaken he ?_,Head.weaken h.cr.2.1 ?_⟩
  · intro a ha c hc
    exact h.sep a ha c (List.mem_cons_of_mem _ hc)
  · rw [Rat.cast_add]
    exact add_le_add_right hr _
  · push_cast
    exact add_le_add_right hr _

theorem branch {x : Val} {l r : List Col} {p q : ℚ}
    (h : State x l r p q) (hn : l.length + r.length ≠ 0) :
    (∃ a t, l = a :: t ∧ (low p a : ℝ) ≤ x a.name ∧
      State x t r (low p a + 2) (low p a + gapL)) ∨
    (∃ b t, r = b :: t ∧ (low q b : ℝ) ≤ x b.name ∧
      State x l t (low q b + gapR) (low q b + 2)) := by
  cases l with
  | nil =>
    cases r with
    | nil => exact (hn rfl).elim
    | cons b t => exact Or.inr ⟨b,t,rfl,removeRight h trivial⟩
  | cons a s =>
    cases r with
    | nil => exact Or.inl ⟨a,s,rfl,removeLeft h trivial⟩
    | cons b t =>
      rcases h.sep a (List.mem_cons_self ..) b (List.mem_cons_self ..) with h1 | h2
      · exact Or.inl ⟨a,s,rfl,removeLeft h h1⟩
      · exact Or.inr ⟨b,t,rfl,removeRight h h2⟩

noncomputable def cost (x : Val) (l : List Col) : ℝ :=
  (l.map fun a => x a.name).sum

theorem cost_cons (x : Val) (a : Col) (l : List Col) :
    cost x (a :: l) = x a.name + cost x l := by simp [cost]

theorem objective_cost (x : Val) : objective x = cost x leftCols + cost x rightCols := by
  rw [objective, records.2.2.1, records.2.2.2.1]
  have appendSum (s t : List ℝ) : (s ++ t).sum = s.sum + t.sum := by
    induction s with
    | nil => simp
    | cons a l ih => simp [ih,add_assoc]
  simp [linear,allCols,unitTerm,scalar,cost,Function.comp_def,appendSum]

/- A numerical lower bound for n remaining columns starting at t.
   Applying the same dichotomy, the new minimum advances by at least 2. -/
def stairs : Nat → ℚ → ℚ
  | 0, _ => 0
  | n+1, t => t + stairs n (t+2)

theorem stairs_le (n : Nat) {x : Val} {l r : List Col} {p q t : ℚ}
    (h : State x l r p q) (hn : l.length + r.length = n)
    (hp : t ≤ p) (hq : t ≤ q) :
    (stairs n t : ℝ) ≤ cost x l + cost x r := by
  induction n generalizing l r p q t with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l r
    simp [stairs,cost]
  | succ n ih =>
    rw [stairs, Rat.cast_add]
    rcases branch h (by omega) with ⟨a,s,rfl,ha,hs⟩ | ⟨b,s,rfl,hb,hs⟩
    · have ht : t ≤ low p a := hp.trans (le_max_left ..)
      have hle : (t : ℝ) ≤ x a.name := (Rat.cast_le.mpr ht).trans ha
      have rest := ih hs (by simp only [List.length_cons] at hn; omega)
        (add_le_add ht (le_refl 2)) (add_le_add ht gaps.1)
      rw [cost_cons]
      linarith only [hle,rest]
    · have ht : t ≤ low q b := hq.trans (le_max_left ..)
      have hle : (t : ℝ) ≤ x b.name := (Rat.cast_le.mpr ht).trans hb
      have rest := ih hs (by simp only [List.length_cons] at hn; omega)
        (add_le_add ht gaps.2.1) (add_le_add ht (le_refl 2))
      rw [cost_cons]
      linarith only [hle,rest]

/- A checked branch can stop early only when the staircase suffices.
   Otherwise every nonempty list contributes one mandatory recursive check. -/
def checkTree : Nat → List Col → List Col → ℚ → ℚ → ℚ → Bool
  | 0, _, _, _, _, z => decide (z ≤ 0)
  | n+1, l, r, p, q, z =>
    decide (z ≤ stairs (n+1) (min p q)) ||
      ((match l with
        | [] => true
        | a :: t =>
          let y := low p a
          checkTree n t r (y + 2) (y + gapL) (z - y)) &&
       (match r with
        | [] => true
        | b :: t =>
          let y := low q b
          checkTree n l t (y + gapR) (y + 2) (z - y)))

theorem sound (n : Nat) {x : Val} {l r : List Col} {p q z : ℚ}
    (h : State x l r p q) (hn : l.length + r.length = n)
    (ok : checkTree n l r p q z = true) :
    (z : ℝ) ≤ cost x l + cost x r := by
  induction n generalizing l r p q z with
  | zero =>
    rw [checkTree, decide_eq_true_eq] at ok
    have st := stairs_le 0 h hn (min_le_left p q) (min_le_right p q)
    exact (Rat.cast_le.mpr ok).trans st
  | succ n ih =>
    rw [checkTree.eq_def] at ok
    dsimp only at ok
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with stop | ⟨left,right⟩
    · exact (Rat.cast_le.mpr stop).trans
        (stairs_le (n+1) h hn (min_le_left p q) (min_le_right p q))
    rcases branch h (by omega) with ⟨a,s,rfl,ha,hs⟩ | ⟨b,s,rfl,hb,hs⟩
    · have rest := ih (z := z - low p a) hs (by simp only [List.length_cons] at hn; omega) left
      rw [Rat.cast_sub] at rest
      rw [cost_cons]
      linarith only [ha,rest]
    · have rest := ih (z := z - low q b) hs (by simp only [List.length_cons] at hn; omega) right
      rw [Rat.cast_sub] at rest
      rw [cost_cons]
      linarith only [hb,rest]

def lowerBound : ℚ := 21814052279325406211 / 12500000000000000

theorem tree : checkTree 40 leftCols rightCols 0 0 lowerBound = true := by
  native_decide

theorem globalBound (x : Val) (h : Feasible x) : (lowerBound : ℝ) ≤ objective x := by
  rw [objective_cost]
  exact sound 40 (initial h) (by native_decide) tree

-- These are comparisons of two numbers. The tolerance-only input is no primal certificate.
theorem comparison :
    0 < candidateValue ∧ candidateValue < lowerBound ∧
    lowerBound = 174512418234603249688/100000000000000000 ∧
    |candidateValue - lowerBound| = 4616645406211/12500000000000000 ∧
    |candidateValue - lowerBound| / min |candidateValue| |lowerBound| =
      242981337169/1148107771720000000 ∧
    |candidateValue - lowerBound| / min |candidateValue| |lowerBound| < 1/10000 := by
  native_decide

end Support26

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x hx
  rw [objective_value]
  exact (Rat.cast_le.mpr Support26.comparison.2.1.le).trans (Support26.globalBound x hx)

#print axioms Support26.diagnostics
#print axioms Support26.transcription
#print axioms Support26.globalBound
#print axioms Support26.comparison
