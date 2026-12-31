import Statement
import Mathlib.Tactic.NormNum

open Portable MilpGoal.Statement
namespace Brazil
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/- Integer forms. A pair (a,b) means dot a ≤ b. -/
abbrev Z := String → ℤ
abbrev L := List (String × ℤ)
abbrev Bound := L × ℤ
def dot (z : Z) (a : L) : ℤ := (a.map fun t => t.2 * z t.1).sum
def scale (k : ℤ) (a : L) : L := a.map fun t => (t.1,k*t.2)
def one (v : String) : L := [(v,1)]
def holds (z : Z) (b : Bound) := dot z b.1 ≤ b.2

@[simp] theorem dot_nil (z : Z) : dot z [] = 0 := rfl
@[simp] theorem dot_cons (z : Z) (n : String) (k : ℤ) (l : L) :
    dot z ((n,k)::l) = k*z n + dot z l := by simp [dot]
@[simp] theorem dot_one (z : Z) (n : String) : dot z (one n) = z n := by simp [one]
@[simp] theorem dot_add (z : Z) (a b : L) : dot z (a ++ b) = dot z a + dot z b := by
  induction a with
  | nil => simp
  | cons t l ih =>
    rcases t with ⟨n,k⟩
    rw [List.cons_append, dot_cons, dot_cons, ih, add_assoc]
theorem dot_perm (z : Z) {a b : L} (h : a.Perm b) : dot z a = dot z b := by
  induction h with
  | nil => rfl
  | cons t _ ih =>
    rcases t with ⟨n,k⟩
    rw [dot_cons, dot_cons, ih]
  | swap t u l =>
    rcases t with ⟨n,k⟩
    rcases u with ⟨m,j⟩
    simp only [dot_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
@[simp] theorem dot_scale (z : Z) (k : ℤ) (a : L) : dot z (scale k a) = k * dot z a := by
  induction a with
  | nil => simp [scale]
  | cons t a ih =>
    rcases t with ⟨n,c⟩
    change dot z ((n,k*c)::scale k a) = _
    rw [dot_cons, dot_cons, ih, mul_add, mul_assoc]

/- The index is used only as a hint. Read back the actual records. -/
def vars := model.variables.toArray
def rows := model.rows.toArray
def vi := Std.HashMap.ofList ((model.variables.map Variable.name).zipIdx)
def ri := Std.HashMap.ofList ((model.rows.map Row.name).zipIdx)
def vget (n : String) := vars[vi.getD n 0]?
def rget (n : String) := rows[ri.getD n 0]?
def known (n : String) : Bool := (vget n).any (fun v => v.name == n)
theorem vmem {n : String} {v : Variable} (h : vget n = some v) : v ∈ model.variables := by
  have hv : v ∈ vars := Array.mem_of_getElem? h
  simpa [vars] using hv
theorem rmem {n : String} {r : Row} (h : rget n = some r) : r ∈ model.rows := by
  have hr : r ∈ rows := Array.mem_of_getElem? h
  simpa [rows] using hr

def checkedV (v : Variable) : Bool :=
  (match v.domain with | .integer => true | _ => false) &&
    v.lower == some (0,1) && (v.upper == none || v.upper == some (1,1))
def checkedTerm (a : String × Scalar) := a.2.2 == 1 && known a.1
def checkedR (r : Row) : Bool :=
  r.signedRange == none && r.rhs.2 == 1 && r.coefficients.all checkedTerm
theorem columnsOK : model.variables.all checkedV = true := by native_decide
theorem matrixOK : model.rows.all checkedR = true := by native_decide

noncomputable def integerVal (x : Val) (n : String) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, 0 ≤ k ∧ (k : ℝ) = x n then h.choose else 0
theorem nn (x : Val) (n : String) : 0 ≤ integerVal x n := by
  unfold integerVal
  split
  · exact (Exists.choose_spec ‹∃ k : ℤ, 0 ≤ k ∧ (k : ℝ) = x n›).1
  · exact le_rfl

variable {x : Val}
theorem readV (hx : Feasible x) {v : Variable} (hv : v ∈ model.variables) :
    (integerVal x v.name : ℝ) = x v.name := by
  have h := List.all_eq_true.mp columnsOK v hv
  have vi' := (hx.1 v hv).1
  have hlow : v.lower = some (0,1) := by
    simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have hl := (hx.1 v hv).2.1 (0,1) hlow
  norm_num [scalar] at hl
  have hex : ∃ k : ℤ, 0 ≤ k ∧ (k : ℝ) = x v.name := by
    cases hd : v.domain with
    | continuous => simp [checkedV, hd] at h
    | integer =>
      rw [hd] at vi'
      obtain ⟨k,hk⟩ := vi'
      rw [hk] at hl
      exact ⟨k, by exact_mod_cast hl, hk.symm⟩
  unfold integerVal
  rw [dif_pos hex]
  exact hex.choose_spec.2
theorem readName (hx : Feasible x) {n : String} (h : known n = true) :
    (integerVal x n : ℝ) = x n := by
  unfold known at h
  cases he : vget n with
  | none => simp [he] at h
  | some v =>
    have hn : v.name = n := by simpa [he] using h
    simpa only [hn] using readV hx (vmem he)

def numerators (l : Terms) : L := l.map fun t => (t.1,t.2.1)
theorem readL (hx : Feasible x) (l : Terms) (hl : l.all checkedTerm = true) :
    linear x l = (dot (integerVal x) (numerators l) : ℝ) := by
  induction l with
  | nil => simp [linear,numerators]
  | cons t l ih =>
    rcases t with ⟨n,c,d⟩
    simp only [List.all_cons, checkedTerm, Bool.and_eq_true, beq_iff_eq] at hl
    have he := readName hx hl.1.2
    specialize ih hl.2
    unfold linear at ih ⊢
    simp only [scalar,numerators] at ih
    simp only [numerators,List.map_cons,List.sum_cons,dot_cons,Int.cast_add,Int.cast_mul,
      scalar,hl.1.1,Nat.cast_one,div_one,he,ih]

/- Check a signed row multiplier or the upper bound of a binary column. -/
def permitted (s : Sense) (k : ℤ) : Bool :=
  match s with
  | .eq => true
  | .le => decide (0 ≤ k)
  | .ge => decide (k ≤ 0)
def zeroB : Bound := ([],0)
def useRow (r : Row) (k : ℤ) : Bound :=
  if permitted r.sense k then (scale k (numerators r.coefficients), k*r.rhs.1) else zeroB
theorem useRow_ok (hx : Feasible x) (r : Row) (hr : r ∈ model.rows) (k : ℤ) :
    holds (integerVal x) (useRow r k) := by
  have hc := List.all_eq_true.mp matrixOK r hr
  simp only [checkedR, Bool.and_eq_true, beq_iff_eq] at hc
  have ha := hx.2 r hr
  unfold rowOK at ha
  dsimp only at ha
  rw [hc.1.1, readL hx _ hc.2] at ha
  have hrhs : scalar r.rhs = (r.rhs.1 : ℝ) := by simp [scalar,hc.1.2]
  rw [hrhs] at ha
  unfold useRow
  split
  next hk =>
    simp only [holds, dot_scale]
    cases hs : r.sense <;> simp only [hs, permitted, decide_eq_true_eq] at ha hk
    · apply le_of_eq
      exact congrArg (k * ·) (Int.cast_injective ha)
    · exact mul_le_mul_of_nonneg_left (Int.cast_le.mp ha) hk
    · exact mul_le_mul_of_nonpos_left (Int.cast_le.mp ha) hk
  · exact le_refl 0

inductive Ref
  | row (n : String) (k : ℤ)
  | up (n : String) (k : ℕ)
open Ref
def cite : Ref → Bound
  | .row n k => match rget n with
    | some r => useRow r k
    | none => zeroB
  | .up n k => match vget n with
    | some v => if v.upper == some (1,1) then ([(v.name,k)],k) else zeroB
    | none => zeroB
theorem cite_ok (hx : Feasible x) (a : Ref) : holds (integerVal x) (cite a) := by
  cases a with
  | row n k =>
    simp only [cite]
    split
    next h => exact useRow_ok hx _ (rmem h) _
    · exact le_refl 0
  | up n k =>
    simp only [cite]
    split
    next v h =>
      split
      next huu =>
        have hv := vmem h
        have hu := (hx.1 v hv).2.2 (1,1) (beq_iff_eq.mp huu)
        rw [← readV hx hv] at hu
        norm_num [scalar] at hu
        simp only [holds,dot_cons,dot_nil,add_zero]
        have hui : integerVal x v.name ≤ 1 := by
          apply (Int.cast_le (R := ℝ)).mp
          simpa using hu
        simpa using mul_le_mul_of_nonneg_left hui (Int.natCast_nonneg k)
      · exact le_refl 0
    · exact le_refl 0

def combine (refs : List Ref) : Bound :=
  (refs.flatMap fun r => (cite r).1, (refs.map fun r => (cite r).2).sum)
theorem combine_ok (hx : Feasible x) (rs : List Ref) :
    holds (integerVal x) (combine rs) := by
  induction rs with
  | nil => exact le_refl 0
  | cons a l ih =>
    have ha := cite_ok hx a
    simp only [holds,combine,List.flatMap_cons,List.map_cons,List.sum_cons,dot_add] at *
    exact add_le_add ha ih

/- Gather adjacent equal names in a sorted permutation and test the sums.
   Soundness only needs permutation, even if the same name occurs in several runs. -/
def runs (n : String) (k : ℤ) : L → Bool
  | [] => decide (0 ≤ k)
  | (m,c)::l => if n = m then runs n (k+c) l else decide (0 ≤ k) && runs m c l
theorem runs_ok (z : Z) (hz : ∀ n, 0 ≤ z n) (l : L) (n : String) (k : ℤ)
    (h : runs n k l = true) : 0 ≤ k*z n + dot z l := by
  induction l generalizing n k with
  | nil =>
    simp [runs] at h
    simpa using mul_nonneg h (hz n)
  | cons t l ih =>
    rcases t with ⟨m,c⟩
    rw [dot_cons]
    simp only [runs] at h
    split at h
    next e =>
      subst m
      simpa only [add_mul,add_assoc] using ih n (k+c) h
    next =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      exact add_nonneg (mul_nonneg (of_decide_eq_true h1) (hz n)) (ih m c h2)
def positive (l : L) := runs "" 0 (l.mergeSort fun a b => decide (a.1 ≤ b.1))
theorem positive_ok (z : Z) (hz : ∀ n, 0 ≤ z n) (l : L) (h : positive l = true) :
    0 ≤ dot z l := by
  have hp := List.mergeSort_perm l (fun a b => decide (a.1 ≤ b.1))
  have e : dot z (l.mergeSort fun a b => decide (a.1 ≤ b.1)) = dot z l :=
    dot_perm z hp
  simpa only [zero_mul,zero_add,e] using runs_ok z hz _ "" 0 h

structure Claim where
  lhs : L
  rhs : ℤ
  refs : List Ref
def check (c : Claim) : Bool :=
  let b := combine c.refs
  decide (b.2 ≤ c.rhs) && positive (b.1 ++ scale (-1) c.lhs)
def Valid (z : Z) (c : Claim) := dot z c.lhs ≤ c.rhs
theorem check_ok (hx : Feasible x) (c : Claim) (h : check c = true) :
    Valid (integerVal x) c := by
  have hc := combine_ok hx c.refs
  unfold check at h
  obtain ⟨hb,hl⟩ := Bool.and_eq_true_iff.mp h
  have he := positive_ok _ (nn x) _ hl
  simp only [dot_add,dot_scale] at he
  have hr : (combine c.refs).2 ≤ c.rhs := of_decide_eq_true hb
  unfold holds at hc
  unfold Valid
  omega

/- Instance data. The last list selects the s5 terms used in the bound.
   Each entry gives the S suffix and the number of #2 columns per time. -/
structure Block where
  id : String
  load : ℤ
  quota : ℤ
  bonus : ℤ
  score : ℤ
  selected : List (String × Nat)

def blocks : List Block := [
  ⟨"T1",15,3,0,0,[]⟩,
  ⟨"T2",15,3,0,0,[]⟩,
  ⟨"T3",12,3,0,1,[("S1",2),("S2",2),("S3",2)]⟩,
  ⟨"T4",6,2,0,2,[("S1",1),("S2",1),("S3",1)]⟩,
  ⟨"T5",15,3,0,0,[]⟩,
  ⟨"T6",13,3,0,-1,[("S1",1),("S4",1),("S5",1),("S6",1),("S7",1),("S8",1)]⟩,
  ⟨"T7",8,2,0,-1,[]⟩,
  ⟨"T8",11,3,0,2,[]⟩,
  ⟨"T9",10,2,0,0,[]⟩,
  ⟨"T10",10,2,1,-3,[]⟩,
  ⟨"T11",10,2,1,-3,[]⟩,
  ⟨"T12",15,3,0,0,[]⟩,
  ⟨"T13",15,3,0,0,[]⟩,
  ⟨"T14",15,3,0,0,[]⟩,
  ⟨"T15",15,3,0,0,[]⟩,
  ⟨"T16",15,3,0,0,[]⟩]
def days := ["Mo","Tu","We","Th","Fr"]
def slots : List Nat := [1,2,3,4,5]
def time (d : String) (j : Nat) := d ++ "_" ++ toString j
def q (i d : String) (j : Nat) := "q(" ++ i ++ "," ++ time d j ++ ")"
def p (i d : String) := "p(" ++ i ++ ",gr_" ++ d ++ ")"
def h (i d : String) (j : Nat) := "hRTGT(" ++ i ++ ",gr_" ++ d ++ "," ++ time d j ++ ")"
def nL (i d : String) : L :=
  [(q i d 1,1),(q i d 2,1),(q i d 3,1),(q i d 4,1),(q i d 5,1)]
def wL (i d : String) : L :=
  [(q i d 1,2),(q i d 2,-1),(q i d 3,-2),(q i d 4,-1),(q i d 5,2)]
def hL (i d : String) : L := [(h i d 2,1),(h i d 3,1),(h i d 4,1)]
def group (t : Block) := "MaxNofDaysConstraint_T_days_" ++ toString t.quota
def s15 (t : Block) := "s15(" ++ group t ++ "," ++ t.id ++ ")"
def s14 (t : Block) := "s14(noIDLETimesT," ++ t.id ++ ")"
def tag (a : String × Nat) := "DistributeSplit_" ++ toString a.2
def s5L (t : Block) : L :=
  t.selected.map fun a => ("s5(" ++ tag a ++ "," ++ t.id ++ "-" ++ a.1 ++ ")",1)
def target (t : Block) : ℤ := (t.selected.map fun a => (a.2 : ℤ)).sum
def adjust (t : Block) : ℤ := if t.selected.isEmpty then 0 else 3
def cap (t : Block) : ℤ := if t.bonus = 1 then 4 else 5
def subs (t : Block) (a : String × Nat) :=
  (List.range a.2).map fun k => t.id ++ "-" ++ a.1 ++ "#2#" ++ toString (k+1)
def mL (t : Block) (d : String) : L :=
  (t.selected.flatMap (subs t)).flatMap fun u =>
    slots.map fun j => ("y(" ++ u ++ "," ++ time d j ++ ")",1)
def week (f : String → L) : L := f "Mo" ++ f "Tu" ++ f "We" ++ f "Th" ++ f "Fr"
def cut (i : String) := "cutQ(" ++ i ++ ")"
def yq (i d : String) (j : Nat) := "linkYQCut(" ++ i ++ "," ++ time d j ++ ")"
def assignR (e : String) := "assignTimes(AssignTimes," ++ e ++ ")"
def preferR (e : String) := "preferTimes(PreferredTimes," ++ e ++ ")"

/- Linear implications for one group of five q columns. -/
def bridge (i d : String) (a j b : Nat) : Claim :=
  ⟨[(q i d a,1),(q i d b,1),(q i d j,-1),(h i d j,-1),(p i d,-1)],0,
   row ("flowConservation3(" ++ i ++ ",gr_" ++ d ++ ")") (-1) ::
   (slots.filter fun u => u ≤ a || (j < u && u ≤ b)).map fun u =>
     row ("flowConservationT(" ++ i ++ "," ++ time d u ++ ")") (-1)⟩
def qp (i d : String) (j : Nat) : Claim :=
  ⟨[(q i d j,1),(p i d,-1)],0,
    [row ("linkQP(" ++ i ++ ",gr_" ++ d ++ "," ++ time d j ++ ")") (-1)]⟩
def lengthBound (t : Block) (d : String) : Claim :=
  ⟨nL t.id d,cap t,
    if t.bonus = 1 then
      (slots.map fun j => row (yq t.id d j) 1) ++
      (["S4","S5"].flatMap fun s =>
        let e := t.id ++ "-" ++ s
        [row ("spreadEventsUB(SpreadEvents_2,gr_" ++ e ++ ",gr_" ++ d ++ ")") 2,
         row (preferR e) 1])
    else slots.map fun j => up (q t.id d j) 1⟩
def twiceBound (t : Block) (d : String) : Claim :=
  ⟨scale 2 (mL t d) ++ scale (-1) (nL t.id d),0,
    if t.selected.isEmpty then [] else
      [row (cut t.id) (-1)] ++
      (t.selected.flatMap fun a =>
        let e := t.id ++ "-" ++ a.1
        [row (assignR e) (-1),row (preferR e) 1]) ++
      ((days.filter (· != d)).flatMap fun e => slots.map fun j => row (yq t.id e j) 1)⟩
def dayClaims (t : Block) (d : String) : List Claim :=
  let i := t.id
  [⟨one (p i d),1,[up (p i d) 1]⟩,
   ⟨one (p i d) ++ scale (-1) (nL i d),0,[row ("linkQP2(" ++ i ++ ",gr_" ++ d ++ ")") 1]⟩,
   qp i d 1,qp i d 2,qp i d 3,qp i d 4,qp i d 5,
   bridge i d 1 2 5, bridge i d 1 3 5, bridge i d 1 4 5, bridge i d 2 3 4,
   lengthBound t d,twiceBound t d]
def weekClaims (t : Block) : List Claim :=
  let i := t.id
  [⟨week (nL i),t.load,[row (cut i) 1]⟩,
   ⟨scale (-1) (week (nL i)),-t.load,[row (cut i) (-1)]⟩,
   ⟨week (fun d => one (p i d)) ++ [(s15 t,-1)],t.quota,
     [row ("clusterBusyTimesUB(" ++ group t ++ "," ++ i ++ ")") 1]⟩,
   ⟨week (hL i) ++ [(s14 t,-1)],0,[row ("limitIdleTimesUB(noIDLETimesT," ++ i ++ ")") 1]⟩,
   ⟨scale (-1) (week (mL t) ++ s5L t),-target t,
     t.selected.flatMap fun a =>
       row ("distributeSplitEventsAmmountLB(" ++ tag a ++ "," ++ i ++ "-" ++ a.1 ++ ")") 1 ::
       (subs t a).map fun u => row ("subeventsNotActive(" ++ u ++ ")") (-1)⟩]

/- Total weight and the objective. Select the assignTimes names directly
   from the original rows. Every resulting coefficient is checked. -/
def weight (j : Nat) : ℤ := if j = 1 ∨ j = 5 then 2 else if j = 3 then -2 else -1
def wAll (ts : List Block) := ts.flatMap fun t => week (wL t.id)
def gAll (ts : List Block) := ts.flatMap s5L
def aAll (ts : List Block) := ts.flatMap fun t => one (s14 t)
def bAll (ts : List Block) := ts.flatMap fun t => one (s15 t)
def weightClaim : Claim :=
  ⟨scale (-1) (wAll blocks),0,
    (blocks.flatMap fun t =>
      row (cut t.id) (-2) :: days.flatMap fun d =>
        slots.map fun j => row (yq t.id d j) (2 - weight j)) ++
    (["S1","S2","S3","S4","S5","S6","S7","S8"].flatMap fun s =>
      row (cut s) (-4) :: days.flatMap fun d =>
        slots.flatMap fun j => [row (yq s d j) (2 + weight j),up (q s d j) (2 - weight j).toNat]) ++
    ((model.rows.filter fun r => r.name.startsWith "assignTimes(").map fun r => row r.name (-4))⟩
def costClaim : Claim :=
  ⟨gAll blocks ++ scale 3 (aAll blocks) ++ scale 9 (bAll blocks) ++ [("z",-1)],0,
    [row "z" 1,row "linkS5F(DistributeSplit_1)" 1,row "linkS5F(DistributeSplit_2)" 1,
     row "linkS14F(noIDLETimesT)" 1,row "linkS15F(MaxNofDaysConstraint_T_days_2)" 1,
     row "linkS15F(MaxNofDaysConstraint_T_days_3)" 1]⟩

def Good (z : Z) (cs : List Claim) := ∀ c ∈ cs, Valid z c
theorem good_of_check (hx : Feasible x) {cs : List Claim} (h : cs.all check = true) :
    Good (integerVal x) cs := fun c hc => check_ok hx _ (List.all_eq_true.mp h c hc)
theorem dayTests : (∀ t ∈ blocks, ∀ d ∈ days, (dayClaims t d).all check = true) := by
  native_decide
theorem weekTests : (∀ t ∈ blocks, (weekClaims t).all check = true) := by native_decide
theorem globalWeight : check weightClaim = true := by native_decide
theorem globalCost : check costClaim = true := by native_decide

/- The five-column bound. All arguments here are integer column values. -/
def active (a : ℤ) : ℤ := if a = 0 then 0 else 1
def f (a : ℤ) : ℤ :=
  if a = 1 then 2 else if a = 2 then 1 else if a = 3 then -1 else if a = 4 then -2 else 0
def lengths : List ℤ := [0,1,2,3,4,5]

theorem shape (a b c d e u v w y : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hy : y ≤ 1) (hj : y ≤ a+b+c+d+e)
    (pa : a ≤ y) (pb : b ≤ y) (pc : c ≤ y) (pd : d ≤ y) (pe : e ≤ y)
    (br1 : a+e ≤ y+b+u) (br2 : a+e ≤ y+c+v)
    (br3 : a+e ≤ y+d+w) (br4 : b+d ≤ y+c+v) :
    a+b+c+d+e ∈ lengths ∧ active (a+b+c+d+e) = y ∧
    2*a-b-2*c-d+2*e ≤ f (a+b+c+d+e) + 4*(u+v+w) := by
  refine ⟨?_,?_,?_⟩
  · simp only [lengths,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · unfold active
    split <;> omega
  · have ca : a = 0 ∨ a = 1 := by omega
    have cb : b = 0 ∨ b = 1 := by omega
    have cc : c = 0 ∨ c = 1 := by omega
    have cd : d = 0 ∨ d = 1 := by omega
    have ce : e = 0 ∨ e = 1 := by omega
    rcases ca with rfl|rfl <;> rcases cb with rfl|rfl <;>
      rcases cc with rfl|rfl <;> rcases cd with rfl|rfl <;> rcases ce with rfl|rfl <;>
      norm_num [f] at * <;> omega

def N (z : Z) (t : Block) (d : String) := dot z (nL t.id d)
def LocalFacts (z : Z) (t : Block) (d : String) :=
  N z t d ∈ lengths ∧ active (N z t d) = z (p t.id d) ∧
  dot z (wL t.id d) ≤ f (N z t d) + 4 * dot z (hL t.id d) ∧
  N z t d ≤ cap t ∧ dot z (mL t d) ≤ N z t d / 2

theorem localFacts (hx : Feasible x) (t : Block) (ht : t ∈ blocks) (d : String) (hd : d ∈ days) :
    LocalFacts (integerVal x) t d := by
  have hs := good_of_check hx (dayTests t ht d hd)
  simp only [Good, dayClaims, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Valid, qp, bridge, lengthBound, twiceBound,
    dot_add,dot_one,dot_scale,dot_cons,dot_nil,nL,one_mul,add_zero] at hs
  have hp := shape (integerVal x (q t.id d 1)) (integerVal x (q t.id d 2))
    (integerVal x (q t.id d 3)) (integerVal x (q t.id d 4)) (integerVal x (q t.id d 5))
    (integerVal x (h t.id d 2)) (integerVal x (h t.id d 3)) (integerVal x (h t.id d 4))
    (integerVal x (p t.id d)) (nn x _) (nn x _) (nn x _) (nn x _) (nn x _)
    (nn x _) (nn x _) (nn x _) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simp only [LocalFacts,N,nL,wL,hL,dot_cons,dot_nil,one_mul,add_zero,add_assoc] at hp ⊢
  exact ⟨hp.1,hp.2.1,by omega,by omega,by omega⟩

/- Finite arithmetic on five lengths. No assumption that a tuple can be
   realized is needed, because this test permits every tuple in the box. -/
def Cases (t : Block) : Prop :=
  ∀ a ∈ lengths, ∀ b ∈ lengths, ∀ c ∈ lengths, ∀ d ∈ lengths, ∀ e ∈ lengths,
  a+b+c+d+e = t.load →
  a ≤ cap t → b ≤ cap t → c ≤ cap t → d ≤ cap t → e ≤ cap t →
  let r := active a + active b + active c + active d + active e - t.quota - t.bonus
  let s := f a + f b + f c + f d + f e
  let need := max 0 (target t - (a/2 + b/2 + c/2 + d/2 + e/2))
  0 ≤ r ∧ s ≤ t.score + 8*r ∧ s ≤ t.score - adjust t + 8*r + 3*need

instance (t : Block) : Decidable (Cases t) := by
  unfold Cases
  infer_instance
theorem allCases : ∀ t ∈ blocks, Cases t := by native_decide

theorem sumNN (z : Z) (hz : ∀ n, 0 ≤ z n) (l : List (String × Nat)) (i : String)
    (g : (String × Nat) → String) :
    0 ≤ dot z (l.map fun a => (i ++ g a,1)) := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,dot_cons,one_mul]
    exact add_nonneg (hz _) ih

def BlockFacts (z : Z) (t : Block) : Prop :=
  let e := z (s15 t) - t.bonus
  let w := dot z (week (wL t.id))
  0 ≤ e ∧ w ≤ t.score + 8*e + 4*z (s14 t) ∧
    w ≤ t.score - adjust t + 8*e + 4*z (s14 t) + 3*dot z (s5L t)
theorem blockFacts (hx : Feasible x) (t : Block) (ht : t ∈ blocks) :
    BlockFacts (integerVal x) t := by
  have a := localFacts hx t ht "Mo" (by decide)
  have b := localFacts hx t ht "Tu" (by decide)
  have c := localFacts hx t ht "We" (by decide)
  have d := localFacts hx t ht "Th" (by decide)
  have e := localFacts hx t ht "Fr" (by decide)
  have h := good_of_check hx (weekTests t ht)
  simp only [Good,weekClaims,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
     and_true,Valid,week,dot_add,dot_scale,dot_cons,dot_nil,dot_one] at h
  have hl : N (integerVal x) t "Mo" + N (integerVal x) t "Tu" + N (integerVal x) t "We" +
      N (integerVal x) t "Th" + N (integerVal x) t "Fr" = t.load := by
    unfold N
    omega
  have hc := allCases t ht _ a.1 _ b.1 _ c.1 _ d.1 _ e.1 hl
    a.2.2.2.1 b.2.2.2.1 c.2.2.2.1 d.2.2.2.1 e.2.2.2.1
  have hg : 0 ≤ dot (integerVal x) (s5L t) := by
    unfold s5L
    exact sumNN _ (nn x) t.selected "" (fun a =>
      "s5(" ++ tag a ++ "," ++ t.id ++ "-" ++ a.1 ++ ")")
  unfold LocalFacts at a b c d e
  simp only [BlockFacts,week,dot_add]
  omega

def scores (ts : List Block) := (ts.map Block.score).sum
def adjusts (ts : List Block) := (ts.map adjust).sum
def bonuses (ts : List Block) := (ts.map Block.bonus).sum
def Totals (z : Z) (ts : List Block) : Prop :=
  let e := dot z (bAll ts) - bonuses ts
  let w := dot z (wAll ts)
  0 ≤ e ∧ w ≤ scores ts + 8*e + 4*dot z (aAll ts) ∧
    w ≤ scores ts - adjusts ts + 8*e + 4*dot z (aAll ts) + 3*dot z (gAll ts)

theorem addBlocks (z : Z) (ts : List Block) (hh : ∀ t ∈ ts, BlockFacts z t) : Totals z ts := by
  induction ts with
  | nil =>
    simp [Totals,wAll,aAll,bAll,gAll,scores,adjusts,bonuses]
  | cons t ts ih =>
    have hu := hh t (by simp)
    specialize ih (fun u h => hh u (List.mem_cons_of_mem _ h))
    simp only [BlockFacts,Totals,wAll,aAll,bAll,gAll,scores,adjusts,bonuses,List.flatMap_cons,
      List.map_cons,List.sum_cons,dot_add,dot_one] at hu ih ⊢
    omega

theorem totalNN (z : Z) (hz : ∀ n, 0 ≤ z n) (ts : List Block) :
    0 ≤ dot z (aAll ts) ∧ 0 ≤ dot z (gAll ts) := by
  induction ts with
  | nil => exact ⟨le_refl 0,le_refl 0⟩
  | cons t ts ih =>
    have hg : 0 ≤ dot z (s5L t) := by
      unfold s5L
      exact sumNN _ hz t.selected "" (fun a =>
        "s5(" ++ tag a ++ "," ++ t.id ++ "-" ++ a.1 ++ ")")
    simp only [aAll,gAll,List.flatMap_cons,dot_add,dot_one] at ih ⊢
    exact ⟨add_nonneg (hz _) ih.1, add_nonneg hg ih.2⟩

theorem lower (hx : Feasible x) : 24 ≤ integerVal x "z" := by
  have tot := addBlocks (integerVal x) blocks (blockFacts hx)
  have hw := check_ok hx _ globalWeight
  have hz := check_ok hx _ globalCost
  have hnn := totalNN _ (nn x) blocks
  have hs : scores blocks = -3 := by native_decide
  have hd : adjusts blocks = 9 := by native_decide
  have hb : bonuses blocks = 2 := by native_decide
  simp only [Totals,hs,hd,hb] at tot
  simp only [Valid, weightClaim, costClaim, dot_scale, dot_add, dot_cons, dot_nil] at hw hz
  omega

theorem optimum (hx : Feasible x) : objective solution ≤ objective x := by
  have off : model.offset = (0,1) := by native_decide
  have obj : model.objective = [("z",(1,1))] := by native_decide
  have hv := readName hx (n := "z") (by native_decide)
  have hl := lower hx
  rw [objective_value,objective,off,obj]
  norm_num [candidateValue,scalar,linear]
  rw [← hv]
  simpa using (Int.cast_le (R := ℝ)).mpr hl

/- Additional checks for the input statistics and the zero-gap convention. -/
theorem denseInput :
    Source.parseSolution Source.supplied (model.variables.map Variable.name) false =
      some (some (24,1),Source.nonzero) := by native_decide

theorem sizes :
    model.variables.length = 23968 ∧
    (model.variables.filter fun v => v.upper == some (1,1)).length = 23874 ∧
    (model.variables.filter fun v => v.upper == none).length = 94 ∧
    model.rows.length = 14646 ∧
    (model.rows.map fun r => r.coefficients.length).sum = 133184 ∧
    Source.nonzero.length = 1494 := by native_decide

theorem gapArithmetic :
    |candidateValue - dual| = 0 ∧ 0 < candidateValue * dual ∧
    |candidateValue - dual| / min |candidateValue| |dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| ≤ 1/10000 := by
  native_decide
end Brazil

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x hx
  exact Brazil.optimum hx
