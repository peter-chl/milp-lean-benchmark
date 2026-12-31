import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

open Portable MilpGoal.Statement
namespace MilpProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/- Each name is an original binary column. The mask indexes the original AA and Adj rows. The fields h and age use scales 10000 and 200000, respectively. -/
structure Item where
  name : String
  h : Nat
  age : Nat
  cost : Nat
  mask : Nat
deriving Inhabited

abbrev Items := List Item
abbrev Stages := List (Nat × Items)
abbrev Prices := List (Nat × Nat)

def bit (i m : Nat) := (m.testBit i).toNat
def useBit (i : Nat) (z : Item) := bit i z.mask
def total (f : Item → Nat) (xs : Items) := (xs.map f).sum
def masks : Items → Nat
  | [] => 0
  | z :: zs => z.mask ||| masks zs

def allItems : Stages → Items
  | [] => []
  | (_,xs) :: ss => xs ++ allItems ss

def missed : Prices → Nat → Nat
  | [], _ => 0
  | (i,w) :: ps, m => (if m.testBit i then 0 else w) + missed ps m

def allowed (m b e : Nat) (z : Item) : Bool :=
  z.cost < b && z.age ≤ e && m &&& z.mask == 0

-- A suffix stores the largest possible additional sum and a union of its bits.
abbrev Visit := Nat → Nat → Nat → Nat → Bool
structure Scan where
  room : Nat
  bits : Nat
  visit : Visit

def scan (ps : Prices) (lo hi : Nat) (next : Visit) : Items → Scan
  | [] => ⟨0, 0, next⟩
  | z :: zs =>
    let r := scan ps lo hi next zs
    ⟨z.h + r.room, z.mask ||| r.bits, fun s m b e =>
      ((s + z.h ≤ hi && allowed m b e z) &&
        r.visit (s+z.h) (m ||| z.mask) (b-z.cost) (e-z.age)) ||
      ((lo ≤ 5*(s+r.room) && (ps.isEmpty || missed ps (m ||| r.bits) < b)) &&
        r.visit s m b e)⟩

/- The arguments following the stage list are the previous h sum, occupied bits, strict remaining loss budget and remaining age capacity. Only the last scan charges missing bits within a stage. -/
def search (ps : Prices) (unit : Nat) : Stages → Visit
  | [], _, m, b, e => decide (missed ps m + unit * e < b)
  | (rate,xs) :: ss, prev, m, b, e =>
    let ys := xs.filter (allowed m b e)
    let future := (allItems ss).filter (allowed m b e)
    let best := missed ps (m ||| masks ys ||| masks future)
    if best ≥ b then false else
    let lo := if rate = 0 then 0 else 6*prev - b/rate
    let hi := if rate = 0 then total Item.h ys else 6*prev/5
    let next := fun s u d f =>
      let fee := rate * (6*prev - 5*s)
      decide (fee < d) && search ps unit ss s u (d-fee) f
    (scan (if ss.isEmpty then ps else []) lo hi next ys).visit 0 m b e


@[simp] lemma total_nil (f : Item → Nat) : total f [] = 0 := rfl
@[simp] lemma total_cons (f : Item → Nat) (z : Item) (xs : Items) :
    total f (z::xs) = f z + total f xs := by simp [total, List.sum_append]
@[simp] lemma total_app (f : Item → Nat) (xs ys : Items) :
    total f (xs ++ ys) = total f xs + total f ys := by simp [total, List.sum_append]
@[simp] lemma masks_app (xs ys : Items) : masks (xs ++ ys) = masks xs ||| masks ys := by
  induction xs <;> simp_all [masks, Nat.or_assoc]

def Fits (m : Nat) (xs : Items) := ∀ i, bit i m + total (useBit i) xs ≤ 1

lemma bit_sum (xs : Items) (i : Nat) :
    (masks xs).testBit i = true ↔ 0 < total (useBit i) xs := by
  induction xs with
  | nil => simp [masks]
  | cons z zs ih =>
    simp only [masks, Nat.testBit_or, Bool.or_eq_true, ih, total_cons]
    unfold useBit bit
    cases z.mask.testBit i <;> simp

lemma mask_bound {xs ys : Items} (h : ∀ z ∈ xs, z ∈ ys) (i : Nat)
    (hi : (masks xs).testBit i) : (masks ys).testBit i := by
  have hit : ∀ zs : Items, (masks zs).testBit i = true ↔ ∃ z ∈ zs, z.mask.testBit i = true := by
    intro zs
    induction zs <;> simp_all [masks]
  obtain ⟨z,hz,hb⟩ := (hit xs).mp hi
  exact (hit ys).mpr ⟨z,h _ hz,hb⟩

lemma missed_le (ps : Prices) {m n : Nat}
    (h : ∀ i, m.testBit i = true → n.testBit i = true) : missed ps n ≤ missed ps m := by
  induction ps with
  | nil => simp [missed]
  | cons p ps ih =>
    rcases p with ⟨i,w⟩
    simp only [missed]
    apply Nat.add_le_add _ ih
    cases hi : m.testBit i
    · simp; split <;> omega
    · simp [h i hi]

lemma member_total (f : Item → Nat) {z : Item} {xs : Items} (hz : z ∈ xs) :
    f z ≤ total f xs := by
  induction xs with
  | nil => simp at hz
  | cons a xs ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp hz with rfl|h
    · omega
    · have := ih h
      omega

lemma avail {m b e : Nat} {xs : Items} (hf : Fits m xs) (hc : total Item.cost xs < b)
    (he : total Item.age xs ≤ e) {z : Item} (hz : z ∈ xs) : allowed m b e z = true := by
  have dis : m &&& z.mask = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h'' := Nat.add_le_add_left (member_total (useBit i) hz) (bit i m)
    have ht := h''.trans (hf i)
    unfold useBit bit at ht
    cases hm : m.testBit i <;> cases hz' : z.mask.testBit i <;> simp_all [hm,hz']
  have h1 := lt_of_le_of_lt (member_total Item.cost hz) hc
  have h2 := (member_total Item.age hz).trans he
  simp [allowed,h1,h2,dis]

lemma fits_step {m : Nat} {z : Item} {xs : Items} (h : Fits m (z::xs)) :
    Fits (m ||| z.mask) xs := by
  intro i
  specialize h i
  simp only [total_cons, useBit, bit, Nat.testBit_or] at *
  cases hm : m.testBit i <;> cases hz : z.mask.testBit i <;> simp [hm,hz] at * <;> omega

lemma scan_info (ps : Prices) (lo hi : Nat) (next : Visit) (xs : Items) :
    (scan ps lo hi next xs).room = total Item.h xs ∧
    (scan ps lo hi next xs).bits = masks xs := by
  induction xs <;> simp_all [scan,masks]

lemma smaller {xs ys : Items} (f : Item → Nat) (h : xs.Sublist ys) : total f xs ≤ total f ys := by
  induction h <;> simp_all
  omega

-- A successful continuation on a particular sublist is reached by the scan.
lemma scan_complete (ps : Prices) (lo hi : Nat) (next : Visit)
    {xs ys : Items} (h : xs.Sublist ys) {s m b e : Nat}
    (hf : Fits m xs) (he : total Item.age xs ≤ e)
    (hc : total Item.cost xs + missed ps (m ||| masks xs) < b)
    (hl : lo ≤ 5*(s + total Item.h xs)) (hh : s + total Item.h xs ≤ hi)
    (hn : next (s + total Item.h xs) (m ||| masks xs)
      (b-total Item.cost xs) (e-total Item.age xs) = true) :
    (scan ps lo hi next ys).visit s m b e = true := by
  induction h generalizing s m b e with
  | slnil => simpa [scan,masks] using hn
  | @cons xs ys z h ih =>
    simp only [scan, Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    refine ⟨?_,ih hf he hc hl hh hn⟩
    rw [(scan_info ps lo hi next ys).1,(scan_info ps lo hi next ys).2]
    have hw := smaller Item.h h
    have hb : missed ps (m ||| masks ys) ≤ missed ps (m ||| masks xs) := by
      apply missed_le
      intro i
      simp only [Nat.testBit_or, Bool.or_eq_true]
      exact Or.imp_right (mask_bound (fun _ h' => h.subset h') i)
    have h1 : lo ≤ 5*(s + total Item.h ys) := by omega
    have h2 : missed ps (m ||| masks ys) < b := by omega
    simp [h1,h2]
  | @cons₂ xs ys z h ih =>
    have ha := avail (b := b) hf (by omega) he List.mem_cons_self
    have ft := fits_step hf
    simp only [total_cons, masks, ← Nat.or_assoc] at hc he hl hh hn
    simp only [scan, Bool.or_eq_true]
    left
    have hs : s + z.h ≤ hi := by omega
    have ha' : (decide (s + z.h ≤ hi) && allowed m b e z) = true := by simp [ha,hs]
    rw [Bool.and_eq_true]
    refine ⟨ha',ih ft (by omega) (by omega) (by omega) (by omega) ?_⟩
    simpa only [Nat.add_assoc, Nat.sub_sub] using hn

def legal (sel : Item → Bool) : Stages → Nat → Prop
  | [], _ => True
  | (r,xs) :: ss, p =>
    let s := total Item.h (xs.filter sel)
    (r = 0 ∨ 5*s ≤ 6*p) ∧ legal sel ss s

def fees (sel : Item → Bool) : Stages → Nat → Nat
  | [], _ => 0
  | (r,xs) :: ss, p =>
    let s := total Item.h (xs.filter sel)
    r * (6*p - 5*s) + fees sel ss s

lemma fits_after {xs ys : Items} {m : Nat} (h : Fits m (xs ++ ys)) :
    Fits (m ||| masks xs) ys := by
  induction xs generalizing m with
  | nil => simpa [masks] using h
  | cons z xs ih =>
    rw [masks, ← Nat.or_assoc]
    exact ih (fits_step h)

/- The contrapositive is the exhaustive step. Any selection passing these hypotheses forces the Boolean search to return true. -/
lemma complete (sel : Item → Bool) (ps : Prices) (unit : Nat) (ss : Stages)
    (p m b e : Nat)
    (hl : legal sel ss p)
    (hf : Fits m ((allItems ss).filter sel))
    (he : total Item.age ((allItems ss).filter sel) ≤ e)
    (hb : total Item.cost ((allItems ss).filter sel) + fees sel ss p +
      missed ps (m ||| masks ((allItems ss).filter sel)) +
      unit * (e - total Item.age ((allItems ss).filter sel)) < b) :
    search ps unit ss p m b e = true := by
  induction ss generalizing p m b e with
  | nil => simpa [search,fees,allItems,masks] using hb
  | cons a ss ih =>
    rcases a with ⟨r,ys⟩
    let xs := ys.filter sel
    let tail := (allItems ss).filter sel
    let s := total Item.h xs
    let fee := r*(6*p - 5*s)
    let ys' := ys.filter (allowed m b e)
    let fut := (allItems ss).filter (allowed m b e)
    simp only [allItems,List.filter_append] at hf he hb
    change Fits m (xs ++ tail) at hf
    change total Item.age (xs ++ tail) ≤ e at he
    change total Item.cost (xs ++ tail) + (fee + fees sel ss s) +
      missed ps (m ||| masks (xs ++ tail)) + unit * (e - total Item.age (xs ++ tail)) < b at hb
    change (r = 0 ∨ 5*s ≤ 6*p) ∧ legal sel ss s at hl
    have av := fun (z : Item) (hz : z ∈ xs ++ tail) => avail (b:=b) hf (by omega) he hz
    have sub : xs.Sublist ys' := by
      refine List.sublist_filter_iff.mpr ⟨xs,List.filter_sublist,?_⟩
      exact (List.filter_eq_self.mpr (fun z hz => av z (List.mem_append_left _ hz))).symm
    have sub' : tail.Sublist fut := by
      refine List.sublist_filter_iff.mpr ⟨tail,List.filter_sublist,?_⟩
      exact (List.filter_eq_self.mpr (fun z hz => av z (List.mem_append_right _ hz))).symm
    have hm : missed ps (m ||| masks ys' ||| masks fut) ≤ missed ps (m ||| masks (xs ++ tail)) := by
      apply missed_le
      intro i
      simp only [masks_app, Nat.testBit_or,Bool.or_eq_true,or_assoc]
      exact Or.imp_right (Or.imp (mask_bound (fun _ h => sub.subset h) i)
        (mask_bound (fun _ h => sub'.subset h) i))
    have best : ¬ missed ps (m ||| masks ys' ||| masks fut) ≥ b := by omega
    rw [search, if_neg best]
    simp only [total_app,masks_app,← Nat.or_assoc] at he hb
    apply scan_complete _ _ _ _ sub
    · intro i
      specialize hf i
      rw [total_app] at hf
      omega
    · omega
    · cases ss with
      | nil =>
        have : tail = [] := rfl
        rw [this] at hb
        simp only [masks,Nat.or_zero] at hb
        change total Item.cost xs + missed ps (m ||| masks xs) < b
        omega
      | cons => change total Item.cost xs + 0 < b; omega
    · simp only [zero_add]
      split
      · omega
      · next hr =>
        have hh : (6*p - 5*s) ≤ b/r := by
          rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
          show fee ≤ b
          omega
        change 6*p - b/r ≤ 5*s
        omega
    · simp only [zero_add]
      split
      · exact smaller _ sub
      · next hr =>
        rw [Nat.le_div_iff_mul_le (by decide)]
        have := hl.1.resolve_left hr
        change s * 5 ≤ 6*p
        omega
    · simp only [zero_add, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨show fee < b - total Item.cost xs by omega,
        ih s (m ||| masks xs) (b - total Item.cost xs - fee) (e - total Item.age xs)
          hl.2 (fits_after hf) (by change total Item.age tail ≤ _; omega) ?_⟩
      change total Item.cost tail + fees sel ss s +
        missed ps (m ||| masks xs ||| masks tail) +
        unit * (e - total Item.age xs - total Item.age tail) < _
      rw [Nat.sub_sub]
      omega


/- Verification of rational linear combinations over the original real assignment. -/
abbrev Coeff := String × ℚ
structure Form where
  c : ℚ
  ts : List Coeff

def constF (c : ℚ) : Form := ⟨c,[]⟩
def plus (f g : Form) : Form := ⟨f.c+g.c,f.ts++g.ts⟩
def times (q : ℚ) (f : Form) : Form :=
  ⟨q*f.c, f.ts.map fun t => (t.1,q*t.2)⟩
def dataF (a : Terms) (c : ℚ) : Form :=
  ⟨c,a.map fun p => (p.1,qscalar p.2)⟩
def fieldF (xs : Items) (g : Item → Nat) : Form :=
  ⟨0, xs.filterMap (fun z => if g z = 0 then none else some (z.name, (g z : ℚ)))⟩

noncomputable def lin (x : Val) (ts : List Coeff) :=
  (ts.map fun t => (t.2 : ℝ)*x t.1).sum
noncomputable def ev (x : Val) (f : Form) := (f.c : ℝ) + lin x f.ts

@[simp] lemma lin_nil (x : Val) : lin x [] = 0 := rfl
@[simp] lemma lin_cons (x : Val) (p : Coeff) (ts : List Coeff) :
    lin x (p::ts) = (p.2 : ℝ)*x p.1 + lin x ts := by simp [lin]
@[simp] lemma ev_const (x : Val) (q : ℚ) : ev x (constF q) = q := by simp [ev,constF]
@[simp] lemma ev_plus (x : Val) (f g : Form) : ev x (plus f g) = ev x f + ev x g := by
  simp [ev,plus,lin,List.sum_append]; ring
@[simp] lemma ev_times (x : Val) (q : ℚ) (f : Form) :
    ev x (times q f) = (q : ℝ)* ev x f := by
  have h (ts : List Coeff) : lin x (ts.map fun t => (t.1,q*t.2)) = (q : ℝ) * lin x ts := by
    induction ts <;> simp_all [mul_add,mul_assoc]
  simp [ev,times,h,mul_add]
@[simp] lemma ev_data (x : Val) (ts : Terms) (q : ℚ) :
    ev x (dataF ts q) = (q : ℝ) + linear x ts := by
  simp [ev,dataF,linear,lin,Function.comp_def,castScalar]

def zeroNames := (model.variables.filter (fun v => v.lower == some (0,1))).map Variable.name
def posTerm (s : String) (q : ℚ) : Bool := q == 0 || (0 ≤ q && zeroNames.contains s)

def groupsOK (s : String) (q : ℚ) : List Coeff → Bool
  | [] => posTerm s q
  | (n,v)::ts =>
    if s = n then groupsOK s (q+v) ts
    else posTerm s q && groupsOK n v ts

lemma pos_sound {x : Val} (hx : Feasible x) {s : String} {q : ℚ}
    (h : posTerm s q = true) : 0 ≤ (q : ℝ) * x s := by
  simp [posTerm,zeroNames] at h
  rcases h with rfl|⟨hq,v,⟨hv,hl⟩,rfl⟩
  · simp
  · apply mul_nonneg (Rat.cast_nonneg.mpr hq)
    simpa [scalar] using (hx.1 v hv).2.1 (0,1) (by rw [hl]; rfl)

lemma groups_sound {x : Val} (hx : Feasible x) (s : String) (q : ℚ) (ts : List Coeff)
    (h : groupsOK s q ts = true) : 0 ≤ (q : ℝ)*x s + lin x ts := by
  induction ts generalizing s q with
  | nil => simpa using pos_sound hx (s:=s) (q:=q) h
  | cons p ts ih =>
    rcases p with ⟨n,v⟩
    rw [groupsOK] at h
    split at h
    · subst n
      simpa [add_mul,add_assoc] using ih _ _ h
    · rw [Bool.and_eq_true] at h
      exact add_nonneg (pos_sound hx h.1) (by simpa using ih n v h.2)

def nonnegative (f : Form) : Bool :=
  0 ≤ f.c && groupsOK "" 0 (f.ts.mergeSort (fun a b => decide (a.1 ≤ b.1)))

lemma nn_sound {x : Val} (hx : Feasible x) {f : Form}
    (h : nonnegative f = true) : 0 ≤ ev x f := by
  simp only [nonnegative, Bool.and_eq_true,decide_eq_true_eq] at h
  apply add_nonneg (Rat.cast_nonneg.mpr h.1)
  have t := groups_sound hx _ _ _ h.2
  have e := (List.mergeSort_perm f.ts (fun a b => decide (a.1 ≤ b.1))).map
    (fun p : Coeff => (p.2 : ℝ)*x p.1)
  simpa [lin, e.sum_eq] using t

def usable (r : Row) (q : ℚ) : Bool :=
  match r.sense,r.signedRange with
  | .le,none => decide (0 ≤ q)
  | .ge,none => decide (q ≤ 0)
  | .eq,none => true
  | _,_ => false

/- We add nonpositive multiples of row slacks to the desired form. Unsupported terms receive weight zero. The residual must be nonnegative on the original lower bounds. -/
def combine (w : String → ℚ) : List Row → Form
  | [] => constF 0
  | r :: rs =>
    let q := w r.name
    if q = 0 ∨ usable r q = false then combine w rs
    else plus (times q (dataF r.coefficients (-qscalar r.rhs))) (combine w rs)

lemma combine_sound {x : Val} (hx : Feasible x) (w : String → ℚ) (rs : List Row)
    (hs : rs ⊆ model.rows) : ev x (combine w rs) ≤ 0 := by
  induction rs with
  | nil => simp [combine]
  | cons r rs ih =>
    have hr := hx.2 r (hs List.mem_cons_self)
    specialize ih (fun _ h => hs (List.mem_cons_of_mem _ h))
    rw [combine]
    split
    · exact ih
    · next h =>
      rw [ev_plus, ev_times, ev_data,Rat.cast_neg,← castScalar]
      apply add_nonpos _ ih
      have hu : usable r (w r.name) = true := Bool.eq_true_of_not_eq_false (fun hh => h (Or.inr hh))
      cases hs' : r.sense <;> cases ht : r.signedRange <;>
        simp [usable, rowOK, hs',ht] at hu hr
      · rw [hr,neg_add_cancel,mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.mpr hu) (by linarith only [hr])
      · exact mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hu) (by linarith only [hr])

def check (f : Form) (w : String → ℚ) :=
  nonnegative (plus f (combine w model.rows))

lemma checked {x : Val} (hx : Feasible x) {f : Form} {w : String → ℚ}
    (h : check f w = true) : 0 ≤ ev x f := by
  have hn := nn_sound hx h
  rw [ev_plus] at hn
  linarith only [hn, combine_sound hx w model.rows (by exact fun _ h => h)]


/- Read the integer witnesses for an arbitrary feasible real assignment. -/
open Classical in
noncomputable def chosen (x : Val) (z : Item) : Bool := decide (x z.name = 1)

def binaryNames :=
  (model.variables.filter fun v =>
    match v.domain with
    | .integer => v.lower == some (0,1) && v.upper == some (1,1)
    | .continuous => false).map Variable.name

def Binary (x : Val) (xs : Items) := ∀ z ∈ xs, x z.name = 0 ∨ x z.name = 1

lemma binary_sound {x : Val} (hx : Feasible x) {xs : Items}
    (hc : xs.all (fun z => binaryNames.contains z.name) = true) : Binary x xs := by
  intro z hz
  have hv := List.all_eq_true.mp hc z hz
  simp [binaryNames] at hv
  obtain ⟨v,⟨hv,ht⟩,hn⟩ := hv
  obtain ⟨hint,hlo,hup⟩ := hx.1 v hv
  rw [← hn]
  cases hd : v.domain <;> simp [hd] at ht hint
  obtain ⟨k,hk⟩ := hint
  have l := hlo (0,1) (by rw [ht.1]; rfl)
  have u := hup (1,1) (by rw [ht.2]; rfl)
  rw [hk] at l u ⊢
  norm_num [scalar] at l u
  have hzero : 0 ≤ k := by exact_mod_cast l
  have hone : k ≤ 1 := by exact_mod_cast u
  rcases show k = 0 ∨ k = 1 by omega with h|h <;> simp [h]

lemma field_value {x : Val} {xs : Items} (hx : Binary x xs) (g : Item → Nat) :
    ev x (fieldF xs g) = (total g (xs.filter (chosen x)) : ℝ) := by
  induction xs with
  | nil => simp [fieldF,ev]
  | cons z zs ih =>
    have hz := hx z List.mem_cons_self
    specialize ih (fun _ h => hx _ (List.mem_cons_of_mem _ h))
    simp only [fieldF, ev, Rat.cast_zero, zero_add, List.filterMap_cons] at ih ⊢
    rcases hz with h|h <;> by_cases hg : g z = 0 <;>
      simp [chosen,h,hg, show (fun z => decide (x z.name = 1)) = chosen x from rfl] at ih ⊢ <;>
      simp_all [chosen]

def flow (p xs : Items) :=
  plus (times 6 (fieldF p Item.h)) (times (-5) (fieldF xs Item.h))

def flowChecks (ws : List (String → ℚ)) (p : Items) : Stages → Bool
  | [] => true
  | (r,xs) :: ss =>
    (r == 0 || check (flow p xs) (ws.headD (fun _ => 0))) && flowChecks ws.tail xs ss

def flowCost (p : Items) : Stages → Form
  | [] => constF 0
  | (r,xs) :: ss => plus (times r (flow p xs)) (flowCost xs ss)

lemma flow_sound {x : Val} (hx : Feasible x) (ss : Stages) (p : Items)
    (hp : Binary x p) (h : Binary x (allItems ss)) (ws : List (String → ℚ))
    (hc : flowChecks ws p ss = true) :
    legal (chosen x) ss (total Item.h (p.filter (chosen x))) ∧
    ev x (flowCost p ss) = (fees (chosen x) ss (total Item.h (p.filter (chosen x))) : ℝ) := by
  induction ss generalizing p ws with
  | nil => simp [flowChecks,flowCost,legal,fees]
  | cons a ss ih =>
    rcases a with ⟨r,xs⟩
    simp only [flowChecks,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    have h1 : Binary x xs := fun _ hz => h _ (List.mem_append_left _ hz)
    have h2 : Binary x (allItems ss) := fun _ hz => h _ (List.mem_append_right _ hz)
    obtain ⟨hl,hv⟩ := ih xs h1 h2 ws.tail hc.2
    let a := total Item.h (p.filter (chosen x))
    let b := total Item.h (xs.filter (chosen x))
    have hf : ev x (flow p xs) = ((6*a : Nat) : ℝ) - ((5*b : Nat) : ℝ) := by
      simp [flow, field_value hp,field_value h1,a,b,sub_eq_add_neg]
    have hu : r = 0 ∨ 5*b ≤ 6*a := by
      rcases hc.1 with h0|h0
      · exact Or.inl h0
      · have hh := checked hx h0
        rw [hf, sub_nonneg] at hh
        right
        exact_mod_cast hh
    refine ⟨⟨hu,hl⟩,?_⟩
    rw [flowCost,ev_plus,ev_times,hf,hv,fees]
    change (↑(r : ℚ) : ℝ) * _ + _ = (↑(r * (6*a - 5*b) + fees (chosen x) ss b) : ℝ)
    rcases hu with hz|hz
    · simp [hz,b]
    · rw [Nat.cast_add,Nat.cast_mul r,Nat.cast_sub hz,Rat.cast_natCast]

def unused (xs : Items) (i : Nat) :=
  plus (constF 1) (times (-1) (fieldF xs (useBit i)))

def packChecks (names : List String) (xs : Items) :=
  (List.range names.length).all (fun i =>
    check (unused xs i) (fun n => if n = names[i]?.getD "" then 1 else 0)) &&
  xs.all (fun z => decide (z.mask < 2^names.length))

lemma pack_sound {x : Val} (hx : Feasible x) {xs : Items} (hb : Binary x xs)
    {names : List String} (h : packChecks names xs = true) :
    Fits 0 (xs.filter (chosen x)) := by
  simp only [packChecks,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro i
  simp only [bit,Nat.zero_testBit,Bool.toNat_false,zero_add]
  by_cases hi : i < names.length
  · have hn := checked hx (h.1 i (List.mem_range.mpr hi))
    simp [unused,field_value hb] at hn
    exact hn
  · have hm : (masks (xs.filter (chosen x))).testBit i = false := by
      have hh : ∀ zs : Items, (∀ z ∈ zs, z.mask < 2^i) → (masks zs).testBit i = false := by
        intro zs
        induction zs with
        | nil => simp [masks]
        | cons z zs ih =>
          intro hz
          rw [masks,Nat.testBit_or, Nat.testBit_lt_two_pow (hz z List.mem_cons_self),
            ih (fun _ h' => hz _ (List.mem_cons_of_mem _ h'))]
          rfl
      exact hh _ (fun z hz => lt_of_lt_of_le (h.2 z (List.mem_filter.mp hz).1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hn := bit_sum (xs.filter (chosen x)) i
    simp [hm] at hn
    omega

def unusedCost (xs : Items) : Prices → Form
  | [] => constF 0
  | (i,w)::ps => plus (times w (unused xs i)) (unusedCost xs ps)

lemma unused_value {x : Val} {xs : Items} (hb : Binary x xs)
    (h : Fits 0 (xs.filter (chosen x))) (ps : Prices) :
    ev x (unusedCost xs ps) = (missed ps (masks (xs.filter (chosen x))) : ℝ) := by
  induction ps with
  | nil => simp [unusedCost,missed]
  | cons a ps ih =>
    rcases a with ⟨i,w⟩
    have hl := h i
    have ht := bit_sum (xs.filter (chosen x)) i
    cases hq : (masks (xs.filter (chosen x))).testBit i
    · have he : total (useBit i) (xs.filter (chosen x)) = 0 := by simp [hq] at ht; omega
      simp [unusedCost,missed,hq,unused,field_value hb,he,ih]
    · have he : total (useBit i) (xs.filter (chosen x)) = 1 := by simp [hq] at ht; omega
      simp [unusedCost,missed,hq,unused,field_value hb,he,ih]

def ageSlack (cap : Nat) (xs : Items) :=
  plus (constF cap) (times (-1) (fieldF xs Item.age))

def objDiff :=
  dataF model.objective (qscalar model.offset - candidateValue)

/- The master form is budget + 10000*d*(objective - candidateValue) - loss. A strict improvement would give a selection below the strict budget. -/
def master (ss : Stages) (ps : Prices) (d u cap b : Nat) :=
  let xs := allItems ss
  let loss := plus (plus (plus (fieldF xs Item.cost) (flowCost [] ss))
    (unusedCost xs ps)) (times u (ageSlack cap xs))
  plus (plus (constF b) (times (10000 * (d : ℚ)) objDiff)) (times (-1) loss)

theorem bound (ss : Stages) (ps : Prices) (d u cap b : Nat)
    (names : List String) (ws : List (String → ℚ)) (wa wm : String → ℚ)
    (hd : 0 < d)
    (hb : (allItems ss).all (fun z => binaryNames.contains z.name) = true)
    (hp : packChecks names (allItems ss) = true)
    (hf : flowChecks ws [] ss = true)
    (ha : check (ageSlack cap (allItems ss)) wa = true)
    (hm : check (master ss ps d u cap b) wm = true)
    (ht : search ps u ss 0 0 b cap = false) : Obligation := by
  intro x hx
  rw [objective_value]
  by_contra! h
  have bin := binary_sound hx hb
  have fit := pack_sound hx bin hp
  obtain ⟨leg,fe⟩ := flow_sound hx ss [] (by intro z hz; cases hz) bin ws hf
  let xs := (allItems ss).filter (chosen x)
  have av : ev x (ageSlack cap (allItems ss)) = (cap : ℝ) - total Item.age xs := by
    simp [ageSlack,field_value bin,xs,sub_eq_add_neg]
  have age := checked hx ha
  rw [av,sub_nonneg] at age
  have ea : total Item.age xs ≤ cap := by exact_mod_cast age
  have ob : ev x objDiff = objective x - (candidateValue : ℝ) := by
    rw [objDiff,ev_data,Rat.cast_sub,← castScalar,objective]
    ring
  have neg : ((10000 * (d : ℚ) : ℚ) : ℝ) * ev x objDiff < 0 := by
    rw [ob]
    apply mul_neg_of_pos_of_neg _ (sub_neg.mpr h)
    exact Rat.cast_pos.mpr (mul_pos (by norm_num) (by exact_mod_cast hd))
  have mb := checked hx hm
  simp only [master,ev_plus,ev_const,ev_times,field_value bin,fe,unused_value bin fit,av,
    Rat.cast_neg,Rat.cast_one,Rat.cast_natCast] at mb
  have good : (↑(total Item.cost xs) : ℝ) + ↑(fees (chosen x) ss 0) +
      ↑(missed ps (masks xs)) + (u : ℝ) * (↑cap - ↑(total Item.age xs)) < ↑b := by
    change 0 ≤ (b : ℝ) + _ + (-1) * ((↑(total Item.cost xs) : ℝ) +
      ↑(fees (chosen x) ss 0) + ↑(missed ps (masks xs)) +
      (u : ℝ) * (↑cap - ↑(total Item.age xs))) at mb
    linarith only [mb,neg]
  have cost : total Item.cost xs + fees (chosen x) ss 0 +
      missed ps (0 ||| masks xs) + u * (cap - total Item.age xs) < b := by
    rw [Nat.zero_or]
    apply (Nat.cast_lt (α := ℝ)).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ea]
    exact good
  have hit := complete (chosen x) ps u ss 0 0 b cap leg fit ea cost
  rw [ht] at hit
  contradiction


/- Instance data. The row price at index i is attached to packNames[i]. Bits without a listed price still enforce the packing inequality. -/
def scale : Nat := 41454693043156986359842357338000000
def agePrice : Nat := 191343224023048997136714055746875
def ageCap : Nat := 8015900875
def budget : Nat := 46423346016387630075655700817542281261937
def prices : Prices := [
  (0,179929555896789046824323848597165663480216020),
  (1,109282509311675279252122712971760360961036536),
  (2,41600434899896374980306977122309695884885760),
  (3,31005338038192047311571314983984574378827392),
  (4,25711421667514550185804025612538242211427008),
  (5,21691895273737341836267538772860279053016960),
  (6,18969316498348525849047787682868160956201984),
  (7,16865421149561879982635583608918184741234816),
  (8,14542265312835563279837051936269717592862336),
  (9,786345094840526261208219632102358540125000),
  (10,783893984972494782768698304641162611562500),
  (11,510799498066154823349425256498693448125000),
  (12,368944496565624391960479815297043830000000),
  (13,152323925460946398127180597279152714700000),
  (14,123165787012848156727717622272655345200000),
  (15,73465287055260263304883861203999228000000),
  (16,66977323807677672476302251349336907500000),
  (17,63643986919803865897891499130052703760000),
  (18,54007710540202896040368203601520894000000),
  (19,48394144924172711532597532620665287400000),
  (20,48104247362499285880791478845247432560000),
  (21,40298530820776734541228999839131385500000),
  (22,39689053645012017213536642042090722800000),
  (23,29527595132165339854900853569356147840000),
  (24,27878228417793815771855205554313475320000),
  (25,27140576895509406814200466225691338920000),
  (26,22549051683561361539062223534173031000000),
  (27,22009198817130668386178625538025026080000),
  (28,19890077807121594567379277815862453960000),
  (29,19091988688100004783660551754270445680000),
  (30,14164897207444597387167061340301451960000),
  (31,13663534173425959067262496178719400640000),
  (32,13380471108927865382370109266564838500000),
  (33,10113960605229897883861877586260951300000),
  (34,7518396315034671468722228031331121760000),
  (35,6204170043321606903757988209170918480000),
  (36,6056096089233238425528311831013235200000),
  (37,5466518521037197946103248880548782080000),
  (38,4492318685917342482122474648245591500000),
  (39,2926665909526421260845532383064500000),
  (40,1382822274678535009992141999310625000),
  (41,1218955965971596584736994943223000000),
  (42,1133301020478650400210099405769500000),
  (43,1055556446517594415413084434584062500),
  (44,991021609461867909181391396769950000),
  (45,968645820070201881179958246194062500),
  (46,863256473127701101601345103194500000),
  (47,860512559802325101437663400679725000),
  (48,821024449367703165037519614954000000),
  (49,749162288048668128044260919233125000),
  (50,735643531137389365662032828744762500),
  (51,716167083373966951734741640963325000),
  (52,681452471373888996860852458785475000),
  (53,577574360021294513340857531578437500),
  (54,459206088350811360656735084579350000),
  (55,456000369502018922428768209523175000),
  (56,360357600205317500594749511362875000),
  (57,288736208350655798501054750614000000),
  (58,157675079527400356208515300352000000),
  (59,135292943130241625117182944298900000),
  (60,109021631817624657299179541743000000),
  (61,100401220846577602551060014431920000),
  (62,79440272061476490524362406358400000),
  (63,63169864641333293508211117891675000),
  (64,38429183198354142178100700346560000),
  (65,14688052827311039389203582661440000),
  (66,11089695115010458611526309429800000),
  (67,7300675764223258546801258209840000),
  (68,5729261082810876212596866659100000)]
def items1_0 : Items := [
  ⟨"x314_1",4508265,797834720,0,971334446141134088917485691376737247813579569300946149454777200297395336211259722753⟩,
  ⟨"x234_1",4014320,710420640,19713853921192755337824852706327059470552760,971334446141134088496236524702508501021907458566264420179196818695198891194015814657⟩,
  ⟨"x204_1",3381283,484575040,0,772426451292465487628744366666066767810342472909330⟩,
  ⟨"x222_1",3063367,542128960,57667374812113282576495255835143362394078364,971334446141134088917434269359320960124762226513991232251496489801594286840530081793⟩,
  ⟨"x8_1",2738152,484575040,0,771695700473800036169642524249708626300514506637826⟩,
  ⟨"x29_1",2729609,483063200,70988017502934259792826722734174680278345208,971334446112864535459782375429175741010020762313024677829186915365253191973333894145⟩,
  ⟨"x72_1",1778656,314771520,108941538393854787031497125862990983201870812,971334446141134088917434269359320960124762226513991232251496489801594286840530077697⟩,
  ⟨"x28_1",1284711,227357440,128655392315047542369321978569318042672423572,28269553036454149273332760011886696253239742350009903329945699220681920513⟩,
  ⟨"x2_1",1040570,0,0,4⟩,
  ⟨"x41_1",769544,0,0,8⟩,
  ⟨"x7_1",643131,0,109282509311675279252122712971760360961036536,753586781748746817198774991869333432010090217490⟩,
  ⟨"x19_1",538970,0,0,32⟩,
  ⟨"x4_1",474488,0,0,64⟩,
  ⟨"x5_1",421862,0,0,128⟩,
  ⟨"x1_1",363752,0,0,256⟩]
def items1 : Items := [items1_0].flatten
def items2_0 : Items := [
  ⟨"x314_2",5113622,897564060,0,33025371167893933312546361891929777001905668563436124638938552956417259235705855413248⟩,
  ⟨"x247_2",4694139,826233480,2959752634500165009330844180155175000,1260864198284623334792929283204595641762551656654894293374345388937406489516106032343555686263102687243937058104803840⟩,
  ⟨"x163_2",4656488,0,0,143343663499379469475676305963617439377117574036990756796642296702512053797132835756842258569881725288448⟩,
  ⟨"x234_2",4553352,799223220,0,33025371167893933311703863558581319508322324341966761180387392193212866345671367595008⟩,
  ⟨"x104_2",4519323,796871400,2134810331435931056419981266838562500,33025371167893933312546262462638288476882369404531661029502521895107018960583543228416⟩,
  ⟨"x261_2",4465811,0,0,143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569387154882560⟩,
  ⟨"x158_2",4389110,776747680,5286024240221323741337941891314000000,2808932082360153303219241627441629750635713530859973831804089929240805644645916079166052074497743261761441057734656⟩,
  ⟨"x119_2",4386096,776214240,5551232484236917943893883469421687500,1942668892225729071762066498950153025957721272764859039180064953616261660550256132096⟩,
  ⟨"x147_2",4337949,767693600,5180363713705509737867341374088000000,37888597136155981371810761190390476261986860606447166419294706650121074014791574099030688157714908662105899008⟩,
  ⟨"x252_2",4281767,757751040,2959752634500165009330844180155175000,1260864198284623334792929283204595641762551656654894293374345388937359674543128659349347069081428596321668710331842560⟩,
  ⟨"x174_2",4267244,755180800,12657087312571445308950359827420500000,81612944475149111727777191457426371953685670891266808967498369443755054567720296589654863011181243143387965051371520⟩,
  ⟨"x182_2",4236121,545146920,25663280199800807916179099066622703910567008,1544854329832623681217369791618102985115823476048400⟩,
  ⟨"x105_2",3901751,687578760,3416422152800986887473902202583125000,33025371167893933312546365105805865519886219647360309321263758000823247364241479436288⟩,
  ⟨"x213_2",3872194,508060000,120669792420936486498762595628593956500000,340834535823668537268972482559917510828369916866542105930670995123275583280735233622154320268401940484396679168⟩,
  ⟨"x204_2",3835341,545146920,25601324355738860874076648036469748939927008,1544854329832623681217369791618102985115821328564752⟩,
  ⟨"x125_2",3824243,676782240,7866510226118861369762801211125500000,79111840566198290293404010201069599593011664003988144624656720510660779998105998090345727072942315188876819543621632⟩,
  ⟨"x164_2",3808298,0,0,7237005577332262213973186563042994240829374041602535252466099000494574870528⟩,
  ⟨"x235_2",3736339,508060000,104298209709647034619839265198778591000000,340832242325052547197460871739006461017292845298975331995586075978968151639944617941411139355798645837884555264⟩,
  ⟨"x173_2",3671659,0,0,143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569387154620416⟩,
  ⟨"x212_2",3662247,648113760,0,38478521676166483605871620400281904966044363412140073208237669706161720835376840515721194237285181354149601607680⟩,
  ⟨"x215_2",3540381,626546880,4444397162823700306766885553042000000,79111840566198290293404140571372085000121185184512230798436502265140691252502142277157255522050722269542646135390208⟩,
  ⟨"x246_2",3506604,545146920,61955844061947042102451030152954970640000,1543392828195292778299166106785386702096167543505408⟩,
  ⟨"x236_2",3496499,465615200,104295907941629699792136777227254922000000,5110428660115861103887509778743551296488882141813159449418255627789443155519575041828401442927542265599961858048⟩,
  ⟨"x222_2",3474708,609895080,0,33025371167893933312546259047894944426528033877862214804531991535425657136964396128256⟩,
  ⟨"x188_2",3454278,508060000,70314000779648175959165075231667034900000,340852883812596457841065369126115611004727920110967953016508542937388646231448486804070115147556269371131166720⟩,
  ⟨"x217_2",3437938,608417440,495447153768739802150383275019000000,78804012392788958424558210570589713017268999721461719496343156222920021551162320319904618674251287319665156395368448⟩,
  ⟨"x272_2",3426560,176923360,311542220202377615720944879276665564180000,2350836081389823299401091426237621785830839888859558959497760873953383365318237270275674899766334372827889664⟩,
  ⟨"x254_2",3423309,281086560,221130034691257796299455211838185636175000,1260864198284623334792929283204595641762551656654894293374345388937406442595338134655893783906090752105906434838888448⟩,
  ⟨"x154_2",3379541,0,13380471108927865382370109266564838500000,7237005577332262213973186563042994240829374041602535252466099000498869846016⟩,
  ⟨"x196_2",3313028,483062880,70309155362026940778306670868045786900000,40239433217545804671211852608075115376303339720344654571125735210492669962782270393477157065149772760900173824⟩,
  ⟨"x180_2",3290705,176923360,295170637491088163842021548846850198680000,129969788435622427707428439984136663978732214858086260341016436828884865034240393216⟩,
  ⟨"x185_2",3231673,476664480,18888088441340204234410007113458823270701984,1260864198284623334792929283204595641762551656654894293374345388935863096866501814761106495812727122473512238388871232⟩,
  ⟨"x284_2",3193100,284630720,190979282729055897605948729474392583400000,2662751893164473024980163067998589817717542396578183876490803291651259708291410633321930704532725787032289280⟩,
  ⟨"x114_2",3150276,0,17115174736576200120921833431393878471234816,3016430986494615204238533956533080792761923980901649672542701939911489951087516657314965663017782556671063502954262540845184⟩,
  ⟨"x115_2",3145936,0,17120710312960225624489479105296475768434816,372166763679275700484159350664934086387768847391511838786718779761420838523177260871220639328126722222263410467918728659072⟩]
def items2_35 : Items := [
  ⟨"x318_2",3128648,0,17112561577852254822496234814842716769234816,3016436029951408342731873128250213611144491031108276292119875437293045694539903408957923425583364762596813187274997694988416⟩,
  ⟨"x233_2",3116207,0,31541343123813237028775499907407167987597152,2647174297384980414411076686653782913115343102733697329785091149307733084591495118125930663044157524757030666930004615496064⟩,
  ⟨"x8_2",3105824,545146920,0,1543392828195292778299166106785386702096165396021760⟩,
  ⟨"x29_2",3096133,543446100,0,33025371167837394205630955260034653988298550949460281695687372386552974947230003758080⟩,
  ⟨"x108_2",3042803,0,366675943183219825121234278384820525500000,2688490295434370951845571393405831103104618395418964905990381699012383446543764577240005321003638676288973343633333645475840⟩,
  ⟨"x96_2",3010253,0,381850392019136594984780462218098916580000,2662751893164473024980163067998589817689935411191021621341064268202151606481605563607949044197374942322360320⟩,
  ⟨"x142_2",2965291,0,25884407274739431212313544947616709391567008,1260864198284623334792929283204595641762551656654894293374345388937407951196149324855488062514360460186236796530589712⟩,
  ⟨"x59_2",2870857,508060000,4845417621235180858404363621248000000,340832242325052547197460871738057892222260751026065438486394904637834163925563690440797484975966592221524787200⟩,
  ⟨"x274_2",2866547,176923360,224959294840609012271356140026742486000000,2350836081389823299401091547654427549938906821325928135967692539103810806076957348516368360087081455965962240⟩,
  ⟨"x291_2",2854007,0,14774198549388832569172524171249690584362336,3016430986494615204238533956533080792761923980901649672542701939911489951087516633620471409479844779531819149367783463059712⟩,
  ⟨"x288_2",2849667,0,14779734125772858072740169845152287881562336,3016067857605509232718113592899517869217096366024533062986210128439476422515670515328154521879890067244454417085036490653952⟩,
  ⟨"x24_2",2823469,0,0,7237005577332262213973186563042994240829374041602535252466099000494574804992⟩,
  ⟨"x101_2",2822265,0,340102088455792770400337950987646920500000,3019018279829495251321529047422216623018820736901105515632706096649586342161920226458060312780202381319361753643434180083712⟩,
  ⟨"x169_2",2799659,0,41623496535988469299563751754183508951585760,371843982444514836910452360768433709903477634167408185847614947341853257570425132027349495606181724653696805979007894945796⟩,
  ⟨"x61_2",2729607,483062880,0,37888597136155981371810761190390476261986860606447166419294706650121074014791573465205388043600207913754296320⟩,
  ⟨"x58_2",2720560,481461760,0,4809815209520810450717656262224562232065397860164239095208531909697964083434718092213655548692294534185554542592⟩,
  ⟨"x316_2",2703595,0,17061344617050263353996288187634371154734816,2647174297384980414411076686653782913115343102733697329785091149307733084591495118125930663044157524757030666930004615495808⟩,
  ⟨"x80_2",2693452,476664480,0,1260864198284623334792929283204595641762551656654894293374345388935863096866501814761106495812727122473512238388871168⟩,
  ⟨"x117_2",2671748,0,321965544712189817103609359765430358000000,3016430986494615204238533956533080792761923980901649672542701939911489951087516655921169088109618610325081110913739946721280⟩,
  ⟨"x126_2",2667408,0,327501121096215320671255033668027655200000,372166763679275700484159350664934086387768847391511838786718779761420838523177259477424064419962775876281018427396134535168⟩,
  ⟨"x155_2",2650120,0,319352385988244518678010743214268656000000,3016436029951408342731873128250213611144491031108276292119875437293045694539903408957923425583364762596813187274997694988288⟩,
  ⟨"x91_2",2637679,0,14748133931949226724957275835778719874362336,2647174297384980414411076686653782913115343102733697329785091149307733084591495118125930663044157524757030666930004615495936⟩,
  ⟨"x57_2",2631017,465615200,2543649603900353155916392097579000000,5110428660115861103887509778735014177333593293356970407835535085719237266090146694322897896322167617119519244288⟩,
  ⟨"x267_2",2584486,176923360,190975085910610153610681950059630929900000,2662751893164473024980163067998705609779172727386445192326072956110004876466271204173197427600997484089835520⟩,
  ⟨"x310_2",2553078,0,17043208073306660400699559596412154592234816,330896156741023409489717189367081261841597006565883838775989706490772167642388566543090264330027740529664532712749881360512⟩,
  ⟨"x74_2",2501834,442753440,2134810331435931056419981266838562500,842501748091801543937679748138809683521691122885754713653634924544⟩,
  ⟨"x313_2",2450240,0,295267466657367991535191722968175838400000,2662751893164473024980163189415395581798002343657390797810995933352579047240325641848642504518122025460432896⟩,
  ⟨"x138_2",2441395,0,294200042625858894393312451476893751500000,3016430986494615204238533956533080792761923980901649672542701939911489951087516633620428874183979662223886227541854492033024⟩,
  ⟨"x143_2",2437055,0,299735619009884397960958125379491048700000,3016067857605509232718113592899517869217096366024533062986210128439476422515670515328111986584024949936521495259107519627264⟩,
  ⟨"x285_2",2428954,0,14722981588586841100672577544041344969862336,2688167514199610088271864403509330726620327182194861253051277866592815865591012448396134675742192098063859078072070416892160⟩,
  ⟨"x253_2",2426832,0,311541236657109654206473791350053129680000,2350836081389823299401091426237505993741602572664135388512752186045530095333571629710426516362711830523543552⟩,
  ⟨"x183_2",2425223,176923360,190877273199062364403040688011692855680000,964432311257606591682922734137361584509885702280120257885851143021523086482604032⟩,
  ⟨"x60_2",2403941,425429120,2809417839441685239491041132884500000,5148005341440242435533741468162226764007496147207037156590381809598602183051221710607729404915871800039407878144⟩,
  ⟨"x51_2",2394712,0,13380471108927865382370109266564838500000,4299177984⟩,
  ⟨"x69_2",2303901,407724960,5286024240221323741337941891314000000,2808932082360153303219111257139144343526192350335915631601782635263611024725875366177293394094558408207847273791488⟩]
def items2_70 : Items := [
  ⟨"x263_2",2290977,0,295169653945820202327550460920237764180000,129968746306819291861669627845271585787561535428224269575938872784809179186898927616⟩,
  ⟨"x228_2",2235774,0,283082919000570338236896911146960451640000,1260864198284623334792929283204595641762551656654894293374345388937406444022585827361853664964376721519372776350154752⟩,
  ⟨"x159_2",2225067,0,268135425186253050178064116005923041500000,2647174297384980414411076686653782913115343102733697329785091149307733084591495118125930663044157524757030666930004615495680⟩,
  ⟨"x190_2",2191763,284630720,70314335725740646288044538209419874900000,2662751893164473024980163059445722938292418937811536639809079665977325560948535931883273205107892785764106240⟩,
  ⟨"x10_2",2136835,378159040,2808163997572277400487210115198500000,2361183241434822606848⟩,
  ⟨"x68_2",2085209,369022720,0,38478521676166483605871620400281904966044363405372112963975549254778332587518457726467924792720903984069006589952⟩,
  ⟨"x157_2",2074550,0,249998881442650096881335524783706479000000,330896156741023409489717189367081261841597006565883838775989706490772167642388566543090264330027740529664532712749881360384⟩,
  ⟨"x307_2",2072422,0,320390762720288553735827163479739918560000,2379797140149066442839919063798569471171915627356530543719876725105479174160145984964783071387932688384⟩,
  ⟨"x171_2",2071099,0,0,143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569387150671872⟩,
  ⟨"x72_2",2017489,354117960,0,33025371167893933312546259047894944426528033877862214804531991535425657136964396124160⟩,
  ⟨"x139_2",2016342,0,242983081823867425893365824268548137000000,2688167514199610088271864403509330726620327182194861253051277866592815865591012448396134675742192098063859078072070416891904⟩,
  ⟨"x193_2",2001065,176923360,120665930548583212832375279191585143000000,2350836081389823299401091426237621785830839888859558959497760873953383365318237270275674899766334372291018752⟩,
  ⟨"x70_2",1963343,347455840,7371063072350121567612417936106500000,79111840566198290293404010201069599593011664003981404637989932850712113244334243181379243572202973138623919558754304⟩,
  ⟨"x100_2",1957736,0,19059146849286497164350094454640608558201984,178591075195849975656409822111744962030731328⟩,
  ⟨"x131_2",1950268,194721600,30717253648424837265436707618566464585827392,8749002899132047697490008908691341344509975764770761933295947240118247486382836141230014033052041224⟩,
  ⟨"x73_2",1884262,333460800,3416422152800986887473902202583125000,1942668892225729071762066298082897493583936830019597496534739638340887402516779630592⟩,
  ⟨"x240_2",1866819,0,224958311295341050756885052100130051500000,2350836081389823299401091547654311757849669505130504564982683851195957536092291707951119976683458913661616128⟩,
  ⟨"x71_2",1860900,329326400,3422113063295161062995915658083500000,78804012392788958424558080200287227610159478540937633322563374468440110296766176131795016010509173331866705721294848⟩,
  ⟨"x82_2",1834994,0,221127074938623296134445880994005481000000,1260864198284623334792929283204595641762551656654894293374345388937406442595338134655893783906090752069877637819924480⟩,
  ⟨"x90_2",1623659,0,195659524628892119450142289097996267500000,3016430986494615204238533956533080792761923980901649672542701939911489951087516633620423224964997576331426386361848300568576⟩,
  ⟨"x87_2",1619319,0,201195101012917623017787963000593564700000,371843982444514836910452360768433709903477634167408185847614947341853257570425132027349495606181724653696805979007894945792⟩,
  ⟨"x141_2",1611218,0,14624441070589874325729407381662447485862336,2646851516150219550837369696757282536631051889509593676845987316888165503638742989282060017782710946531916401368741386912000⟩,
  ⟨"x56_2",1608342,284630720,5180363713705509737867341374088000000,18347988927920572092886567162416695553979505300508504139639734164203484818512948178541808760231850739236864⟩,
  ⟨"x79_2",1588315,281086560,2959752634500165009330844180155175000,1260864198284623334792929283204595641762551656654894293374345388937359674364537584153497093425018774353968567632789504⟩,
  ⟨"x207_2",1584758,0,190974102365342192096210862133018495400000,2662751893164473024980163067998589817689935411191021621341064268202151606481605563607949044197374941785489408⟩,
  ⟨"x67_2",1577038,279091040,0,130370302485407109521180530826160446569414428578008167899095778011949847749130919276332449792⟩,
  ⟨"x210_2",1526617,0,16919515211947308001471691142295882203734816,330850765629885163049664643912885896398493554706244262581428230056770476570907801756465748941802639992362210501422512865408⟩,
  ⟨"x208_2",1504989,0,16916902053223362703046092525744720501734816,368172345899110013759535350695741927394665083743229133665308853569272024232893630494994496172205647932474796708062036096⟩,
  ⟨"x28_2",1457219,255777120,0,31082702275668204240784298807722968026302282817340711824729018362482359961724699807744⟩,
  ⟨"x26_2",1425495,0,190876289653794402888569600085080421180000,963390182454470745924110595272283393339206272418129492808287098945837239141138432⟩,
  ⟨"x6_2",1419515,0,171058407946292929940087341181785287500000,178580186160108505625578994124307145447964672⟩,
  ⟨"x45_2",1411005,0,218138686360613562622072348749570759060000,2379728788563916973717282423103972045504248340811815130831238419774028863128921004467182336601083609088⟩,
  ⟨"x50_2",1276947,0,0,143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569387150409728⟩,
  ⟨"x145_2",1230348,0,14578539024759940449722381882151694316862336,2685539873210384933242155938883132349302894024542392453343885730802273526897514842414879351926190547893732061857592555602176⟩,
  ⟨"x89_2",1198606,0,144442563826900650950195661889650653000000,2646851516150219550837369696757282536631051889509593676845987316888165503638742989282060017782710946531916401368741386911744⟩]
def items2_105 : Items := [
  ⟨"x2_2",1180340,0,41422301434975551676545963791182915386885760,680564733841876926926749214863536422916⟩,
  ⟨"x165_2",1130297,0,25663280199800807916179099066622703910567008,48276653205779092976796522916629172988148552040464⟩,
  ⟨"x40_2",1100299,194721600,4581466453580086550848820263590500000,8749002899132047697490008908691341344509975764770761933295947240118247486382836141230014033052041216⟩,
  ⟨"x88_2",1048089,0,126306020083297697653467070667434090500000,330850765629885163049664643912885896398493554706244262581428230056770476570907800362669174033638693646379818460899918741504⟩,
  ⟨"x85_2",1026461,0,123692861359352399227868454116272388500000,368172345899110013759535350695741927394665083743229133665308853569272024232893630494994496172205647932474796708062035968⟩,
  ⟨"x52_2",1001337,0,120664947003315251317904191264972708500000,2350836081389823299401091426237505993741602572664135388512752186045530095333571629710426516362711829986672640⟩,
  ⟨"x23_2",999728,176923360,983545267961514471087926612434500000,15863516225512318773029224946190243375897987899192757274614614828698727935377408⟩,
  ⟨"x25_2",984829,0,39689053645012017213536642042090722800000,7237005577332262213973186563042994240829374041602535252466099000494574862336⟩,
  ⟨"x27_2",865482,0,104293364292025799438980860835157343000000,129953924919396915388655410759190473735356316870187067583741822214056166305768144896⟩,
  ⟨"x41_2",849969,0,30717249066958383685350156769746200995327392,8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215304⟩,
  ⟨"x86_2",817736,0,98540517996966774943170162378897484000000,2685539873210384933242155938883132349302894024542392453343885730802273526897514842414836816630325430585799140031663584575488⟩,
  ⟨"x49_2",794152,0,0,143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855671808⟩,
  ⟨"x7_2",729517,0,25601324355738860874076648036469748939927008,1508600811190199594278608269708116359156563181584⟩,
  ⟨"x46_2",661417,0,102252076359674991113754814730169159500000,140052397971262232282476783230125193050270130121881008819887624141687302979985039583905578116324524032⟩,
  ⟨"x19_2",611328,0,21511737359922352303774007787697997033016960,32⟩,
  ⟨"x14_2",592505,0,0,2097152⟩,
  ⟨"x53_2",583421,0,70309155362026940778306670868045786900000,2662751893164473024980163059445722938264811952424374384659340642528217459138730862169291544772541940517306368⟩,
  ⟨"x4_2",538221,0,18888088441340204234410007113458823270701984,185113607604990524124075786442881907032128⟩,
  ⟨"x5_2",478528,0,16793209191864010303818224071628448113234816,23694541773438787087881700664688884100104320⟩,
  ⟨"x1_2",412612,0,14479998506762973674779211719772796832862336,47852207848256971424537054170092404992⟩,
  ⟨"x81_2",400780,0,61955844061947042102451030152954970640000,46769479642281599342398972932890506124128371605504⟩]
def items2 : Items := [items2_0, items2_35, items2_70, items2_105].flatten
def items3_0 : Items := [
  ⟨"x314_3",5648670,997293400,498239031832160585248043287128535665812500,66050742335787866625092723783859554003811337126872249277877105912834518471411710823424⟩,
  ⟨"x163_3",5281667,0,10317891892737986549173910980702685500000,286687326998758938951352611927234878754235148073981513593284593405024107594265671513684517140038319980544⟩,
  ⟨"x247_3",5232381,921941180,302609013348211235045830146393747328875000,3086785656390585556598332213570773441347027717849600⟩,
  ⟨"x104_3",5066356,891562020,196573305204928721287919127682562081875000,66050742335787866625092524925276576953764738809063322059005043790214037885982714365952⟩,
  ⟨"x261_3",5065390,0,8320921256215127420953788536182000000000,286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319139049178972160⟩,
  ⟨"x234_3",5029777,888025800,443644169759333028198351069390448458937500,66050742335787866623407727117162639016644648683933522360774784386425732691342735184896⟩,
  ⟨"x158_3",4978467,873841140,1092783441542006873105059001886937500,5617864164720306606438483254883259501271427061719947663608179858481611289291832158007585595337059796735328048381952⟩,
  ⟨"x119_3",4975048,873241020,0,3885337784451458143524132997900306051915442545529718078360129907232522722966186754048⟩,
  ⟨"x147_3",4920436,863655300,53845922885861462903544167441062500,75777194272311962743621522380780952523918507242120008328289935253343931825963538692458713108945592501131018240⟩,
  ⟨"x252_3",4856710,852469920,0,2993155710087390424454056863636095998738628872241152⟩,
  ⟨"x174_3",4840237,849578400,2590118882124384817586798801725500000,182926892048495463061693902964924550809911211417766341268970885589632970021189198484043303488829663926828676524539904⟩,
  ⟨"x182_3",4691164,605718800,25962826736829019857266709540473013238942008,3089708659665247362434739583236205970231644804612624⟩,
  ⟨"x98_3",4537252,0,342206922154092811034292617569506858000000,15378636851831057204693021446466362761762419838405387713721915279716846149632⟩,
  ⟨"x213_3",4392185,571567500,49081068488142969207871749217786050000000,681669071647337074537944964877001410128523699868151473508402126916250311679953027008603926804032593419246239744⟩,
  ⟨"x105_3",4365858,768607800,196573305204928721287919127682562081875000,66050742335787866625092730211611731039772439294720618642527516001646494165533005449216⟩,
  ⟨"x125_3",4337752,761380020,4452469365283261660289192890736437500,177924684230593820192947540452211006088563197643209012583287587723444420881960601484451475951376527837456917447311360⟩,
  ⟨"x164_3",4319599,0,10317891892737986549173910980702685500000,14474011154664524427946373126085988481658748083205070504932198000997731213312⟩,
  ⟨"x235_3",4238082,571567500,42422915001423141860949449605451988000000,681664484650105094394921743235179310506369556733017925638232288627635448398371795726343309641451112461416529920⟩,
  ⟨"x204_3",4236550,605718800,25929517355366962761616537366997312312302008,3089708659665247362434739583236205970231642657128976⟩,
  ⟨"x173_3",4164615,0,0,286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319139049178710016⟩,
  ⟨"x212_3",4154004,729127980,1861243315653004064935577418339562500,19777960141549572573351263290872370712471958362057003480390622041535184327419358986576316239087814819714537629941760⟩,
  ⟨"x215_3",4015774,704865240,3358578756235382009417317218178125000,177924684230593820192947801192815976902782240004257184930847151232404243390752889859210347787397835542529616702865408⟩,
  ⟨"x236_3",3966037,523817100,42422915001423141860949449605451988000000,601226901190101306339707032795144517318752429432907970066507572852657289288196457805362219173849266573692370944⟩,
  ⟨"x188_3",3918133,571567500,28594851132900152457086485678280796400000,681705767625192915682130738009397610481239706357003167680077222544476437581379533451663679071993902767831777280⟩,
  ⟨"x217_3",3899576,684469620,4816377240353887780743030509237437500,177309027883775156455255941191251232937077869078156162326660459147962903988073245944056036984482112189208325181669376⟩,
  ⟨"x272_3",3886776,199038780,138048267374841100015327396818200068492500,4701672162779646598802182852475243571661679777719117918995521747906766730636474461321978359448716522400251904⟩,
  ⟨"x246_3",3885406,605718800,335918394810268330696002319869448255515000,3086785656390585556598332213570773404192332939526656⟩,
  ⟨"x254_3",3883062,316222380,89945336325781959819790054783545192000000,3086691814854790160505340065407592651163795869138944⟩,
  ⟨"x251_3",3860697,425428920,368421902443949135142724994881724959185000,56159704785760329696292289153883815817709226902220344890249707520⟩,
  ⟨"x222_3",3838273,677661200,338551748337029885526146037627036956875000,66050742335787866625092518095789888853056067755724429609063983070851314273928792250368⟩,
  ⟨"x154_3",3833277,0,10317891892737986549173910980702685500000,14474011154664524427946373126085988481658748083205070504932198001272609128448⟩,
  ⟨"x196_3",3757917,543445740,28595265336423243636049983971959600337500,80478866435091609342423705216150230752551465469914984631951992374087123721944931915176951033318335428643782656⟩,
  ⟨"x180_3",3732673,199038780,131390691462481293962918438063397584930000,17105965343028721549924141615333464627163574834655080525552695662956857729023475712⟩,
  ⟨"x185_3",3649591,536247540,18906965434259313627898606247404948958964484,356833701247972910326233148338454482005262400⟩,
  ⟨"x284_3",3621929,320209560,77675919621043121664958234896066846400000,5325503786328946049960326135997179635379870822382043242682128536404303212963211681813035683705484613989171200⟩]
def items3_35 : Items := [
  ⟨"x301_3",3607878,219061800,31178177978808554828976304300792434741577392,17498005798264095394980017817386133562193346811435241244523032992962720524775915176170769329617371144⟩,
  ⟨"x218_3",3574209,375143400,368421524031319316980837333640477614560000,3885337784451458143580080184234735734282115316915615111567875007194288369529549488128⟩,
  ⟨"x114_3",3559158,0,16940944585423401561899504114187562731234816,6032861972989230408477067913066161585523847961803299345085403879822979902175033314629928002965575651052444746390874380828800⟩,
  ⟨"x115_3",3554235,0,16946789273826049626891590146052049712434816,744333527358551400968318701329868172775537694783023677573437559522841677046354521742440614042255551986590369032238597668992⟩,
  ⟨"x318_3",3534626,0,16939885844868017231065494312654607905234816,6032872059902816685463746256500427222288982062216552584239750874586091389079806817915844026557238482247396453959992294244480⟩,
  ⟨"x233_3",3508212,0,31413516502990801858450195195841261892097152,5294348594769960828822153373307565826230686205467394659570182298615466169182990236251859830706819791483704317077066415604096⟩,
  ⟨"x108_3",3451517,0,149150822829150731482027544735566914000000,5376980590868741903691142786811662206209236790837929811980763398024766893087529154480008814318783148318621444531959405477888⟩,
  ⟨"x8_3",3430792,605718800,302609013348211235045830146393747328875000,3086785656390585556598332213570773404192330792043008⟩,
  ⟨"x29_3",3420087,603829000,301665726627231863960124159445973583937500,66050742335674788411261910520069307976597101898920563391374744773105949894460007515136⟩,
  ⟨"x96_3",3414593,0,166640931778678832040403275429476168080000,5325503786328946049960326135997179635379870822382043242682128536404303212963211047987735569518726272136511488⟩,
  ⟨"x142_3",3341845,0,25750163795450121719430035110895639846829508,3089709016477170559693897281947008847853314124021776⟩,
  ⟨"x255_3",3286778,0,412215669382838393972197864459491135480000,4760687905660524391642024378710697753026507839428507693657966335514163324819891657893483742373522440192⟩,
  ⟨"x132_3",3262826,320209560,368824557602372867099624894427802266000000,36695977855841144185773134324833391497907679194683862269343174547058907700512919459448122776366122971168768⟩,
  ⟨"x59_3",3256347,571567500,0,681664484650105094394921743233282172916305368187198138619849945945367472969609940725118418733426234487046406144⟩,
  ⟨"x274_3",3251542,199038780,91506747792988552795345146747774313250000,4701672162779646598802182852475243571661679777719117918995521747906766730636474461324396211096952979467534336⟩,
  ⟨"x219_3",3225733,313977420,368423385274634969984902269217895954122500,19701003098197239606139780790676777716758911996294375867416227392908414246328069156335690265950618870589935488860160⟩,
  ⟨"x291_3",3225060,0,14614133930420623132713921046690506452862336,6032861972989230408477067913066161585523847961803299345085403879822979902175033267240939828196699043002924265169681295343872⟩,
  ⟨"x288_3",3220137,0,14619978618823271197706007078554993434062336,6032135715211018465436227185799035738434192732049066125972420256878952845031341030656308711452781188259940608218239191744768⟩,
  ⟨"x24_3",3202547,0,0,14474011154664524427946373126085988481658748083205070504932198000997731147776⟩,
  ⟨"x101_3",3201355,0,138336881699473355746633141400852490000000,6038036559658990502643058094844433246037641473802211031265412193299172684323840452916116637876417407891104795865687519133696⟩,
  ⟨"x169_3",3140525,0,41549130210555648306515936647909592950085760,743687964889029673820904721536867419806955268334816371695229894683706515140850264054698991212363449307393611957947070414852⟩,
  ⟨"x201_3",3108522,0,797002332773582135307389316558672858000000,18791943339869806182932292975751446104505417851794595309369304877544273860178799148805625217024⟩,
  ⟨"x61_3",3096131,543445740,414203523091178963498293678803937500,75777194272311962743621522380780952523918507242120008328289935253343931825963538058633412994830891752779415552⟩,
  ⟨"x58_3",3085869,541644480,0,288232575174967296⟩,
  ⟨"x80_3",3055121,536247540,735643531137389365662032828744762500,356833701247972910326233148338454482005262336⟩,
  ⟨"x316_3",3052479,0,16919052437582275107830789614869886359234816,5294348594769960828822153373307565826230686205467394659570182298615466169182990236251859830706819791483704317077066415603840⟩,
  ⟨"x117_3",3030620,0,130958250150788542946895497926899384000000,6032861972989230408477067913066161585523847961803299345085403879822979902175033311842334853149247758360479962309829192581120⟩,
  ⟨"x293_3",3027364,370492200,235011164407756291645934435506820385315000,177309027883775156455255680450646262122858826717108042635246729917596430438294799403215250381374834745046776418402304⟩,
  ⟨"x126_3",3025697,0,136802938553436607938981529791386365200000,744333527358551400968318701329868172775537694783023677573437559522841677046354518954847464225927659294625584951193409421312⟩,
  ⟨"x155_3",3006088,0,129899509595404212112885696393944558000000,6032872059902816685463746256500427222288982062216552584239750874586091389079806817915844026557238482247396453959992294244352⟩,
  ⟨"x57_3",2984302,523817100,0,601226901190101306339707032778070279008174732520529886901066488712245510429339762794357543814739198871156555776⟩,
  ⟨"x91_3",2979674,0,14603530167718188839497586579580598544862336,5294348594769960828822153373307565826230686205467394659570182298615466169182990236251859830706819791483704317077066415603968⟩,
  ⟨"x166_3",2937966,0,548414316448709421245535803276265870480000,4760687905660524391642024378710697753026507839428507693657966335514163324839698698522049826771841318912⟩,
  ⟨"x267_3",2931593,199038780,77678106350105542096968841963071543212500,5325503786328946049960326135997411219558345454772890384652145912220009752932542329117023410506356727033626624⟩,
  ⟨"x151_3",2886139,0,739986294722104828180989225066683982000000,286458184172037105881500174932568805621923240680524245886116451566638936550037578668048384⟩]
def items3_70 : Items := [
  ⟨"x310_3",2881744,0,16911673806033590295031051971395933253234816,661792313482046818979434378734162523683194013131767677551979412981544335284777133086179697892558115486908500546087087505536⟩,
  ⟨"x74_3",2837773,498097620,0,1685003496183603087875359496277619367043382245771509392122897760256⟩,
  ⟨"x179_3",2833117,0,726388812310169841946682116228456440000000,18791943339869806182932292975751446104503885359268076547505933799312146147220058801456621289472⟩,
  ⟨"x200_3",2822380,0,586247766591330575058701017651064794920000,4760687905660524391642024378710697753026507839428507693657966335514163324859505739150615911170293366784⟩,
  ⟨"x313_3",2779359,0,120099412196826284820421025359050412837500,5325503786328946049960326135997179635379870822382043242682128536404303212963211047990153421166962729203793920⟩,
  ⟨"x138_3",2769327,0,119669865012096382094515465719130920000000,6032861972989230408477067913066161585523847961803299345085403879822979902175033267240854757604968808387058421517823353290752⟩,
  ⟨"x143_3",2764404,0,125514553414744447086601497583617901200000,6032135715211018465436227185799035738434192732049066125972420256878952845031341030656223640861050953644074764566381249691648⟩,
  ⟨"x253_3",2752807,0,138046080645778679583316789751195371680000,4701672162779646598802182852475011987483205145328270777025504372091060190667143180192690518461086066966265856⟩,
  ⟨"x183_3",2750938,199038780,88967198886698130807455647600414018492500,1928864622515213183365845468274723169019771404560240515770493360223431543253630976⟩,
  ⟨"x285_3",2742913,0,14593300523134881009479216348905784906862336,5376335028399220176543728807018661453240654364389722506102555733185631731182024896792267689949389464982877026385315483353344⟩,
  ⟨"x305_3",2736668,0,408564741193362863990518297352387488560000,4759457577127833947434564846207944091008496681623630261662476839548057726297456090191496841998938144768⟩,
  ⟨"x60_3",2726735,478607760,260795818492428711772460435677750000,676380263838863969632170411875329063884196574085596122763699799801276199233007234252846511991272191665626939392⟩,
  ⟨"x51_3",2716225,0,0,283467857920⟩,
  ⟨"x290_3",2705386,313977420,235010070517147243766283563631147827002500,19701003098197239606139780790676777716758911996294375654867285530980016902084403497100897750308779612337336557240320⟩,
  ⟨"x278_3",2686565,219061800,368827342137489787358617900196226750750000,17498005798264095394980017817386133562193346811435241244523032992962720524775915176170769329617371136⟩,
  ⟨"x69_3",2613262,458690580,1092783441542006873105059001886937500,5617864164720306606438222514278288687052384700671831263203565270527222049451750732030068234530690089632538527006720⟩,
  ⟨"x263_3",2598704,0,131388504733418873530907830996392888117500,17103881085422449858406517337603308244822215974931098995398776500625100663515250688⟩,
  ⟨"x113_3",2565739,0,25994904110610154889631020406447499692067008,31828687130226345097944463881396533958087689565677919396936666038155366562457088444858384⟩,
  ⟨"x308_3",2536518,0,357244313716686439279011582149730246480000,4760687905660524391642024378710697753026507839428507693657966335514163324819891657893483742373455331328⟩,
  ⟨"x228_3",2536087,0,123255453431370192859327890292074863402500,3086694669350175572425102181979531514125273763151872⟩,
  ⟨"x159_3",2523941,0,109066102309662088878180998609223012000000,5294348594769960828822153373307565826230686205467394659570182298615466169182990236251859830706819791483704317077066415603712⟩,
  ⟨"x190_3",2486091,320209560,28594851132900152457086485678280796400000,5325503786328946049960326118891445876529623904848748769318681285056434918277462358163883199120156204996755456⟩,
  ⟨"x170_3",2473568,0,722446413657201602332038956467839529920000,4760687905660524391642024378710697753026507839428507693657966335514163324879312779779181995568612245504⟩,
  ⟨"x103_3",2460531,0,663662053801066910603720403254354986920000,4760696449608668075282353958797522431234966250246597120269046123680594613708698300769966876421062131712⟩,
  ⟨"x99_3",2451757,0,362638774652060695467328406136470494800000,15378636851831057204693021446466362761762419838405387713721915279716846206976⟩,
  ⟨"x10_3",2423763,425428920,378412629818161887661241247344625000,32280486072799082912460221779894112646106304111110218842112⟩,
  ⟨"x68_3",2365205,415150560,0,76957043352332967211743240800563809932088726810744225927951098509556665175036915452935849585441807963739966668800⟩,
  ⟨"x211_3",2362330,0,605688616436135360564667315058276159800000,1201492707705511921347199709720373064464021293825617183095210904399998905236693917709279736889344⟩,
  ⟨"x262_3",2353521,0,603429733305150907743055961694207102000000,13536133037466102831164120739382424488780500872614873184799427657728⟩,
  ⟨"x157_3",2353206,0,101687470760977276078443355135269906000000,661792313482046818979434378734162523683194013131767677551979412981544335284777133086179697892558115486908500546087087505408⟩,
  ⟨"x307_3",2350793,0,172237677658587296145193854390167803560000,4759594280298132885679838127597138942343831254713061087439753450210958348320291969929566142775797219328⟩,
  ⟨"x171_3",2349165,0,12813239942132469903076263184427591500000,286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319139040589021184⟩,
  ⟨"x194_3",2332154,0,597950528954045087709588844576856313840000,2323494160506523192149945863341946966697333862825363014946837278042905235092305365769912320⟩,
  ⟨"x139_3",2287180,0,98836457726354258859810767934409374000000,5376335028399220176543728807018661453240654364389722506102555733185631731182024896792267689949389464982877026385315483353088⟩,
  ⟨"x280_3",2279132,0,584353046542110101475281735738628771840000,18791943339869806182932292975751446104505250235094813102775421933338024552754504129269450407936⟩]
def items3_105 : Items := [
  ⟨"x193_3",2269807,199038780,49083255217205389639882356284790746812500,4701672162779646598802182852475243571661679777719117918995521747906766730636474461321978359448716521863380992⟩,
  ⟨"x72_3",2228583,393464400,196573305204928721287919127682562081875000,66050742335787866625092518095789888853056067755724429609063983070851314273928792246272⟩,
  ⟨"x70_3",2226975,390887820,1497335440582377944481739799838562500,177924684230593820192947540452211006088563197643195532609954012403547087374417091667816583164531550644083741559881728⟩,
  ⟨"x100_3",2204656,0,18976543696094008992125263851734518274264484,356833701247972910326233148481373401430097984⟩,
  ⟨"x131_3",2169357,219061800,30809353060848581756559178811615121112702392,17498005798264095394980017817382682689019951529541523866591894480236494970289792203889267516305833992⟩,
  ⟨"x112_3",2146226,0,816294461267500548838640655618458281920000,4760696449608668075282353958797522539074752918849156298937106471759117308262227751089398321935032516608⟩,
  ⟨"x73_3",2137275,375143400,0,3885337784451458143524132596165794987167873660039194993069479276681774242083605839872⟩,
  ⟨"x240_3",2117573,0,91504561063926132363334539680769616437500,4701672162779646598802182852475011987483205145328270777025504372091060190667143180195108370109322524033548288⟩,
  ⟨"x202_3",2111719,0,799860700866937937877058342071129721920000,4760696449608668075282353958797522431234966250246597120269046123680594613728505341398532960819381010432⟩,
  ⟨"x216_3",2111125,0,25961594729148097793980848232971798765427008,31828687130226345097944463881396533957994153460888741610171630208861524449199106614624272⟩,
  ⟨"x71_3",2110777,370492200,2955133924700883715807453090897875000,177309027883775156455255680450646262122858826717107989979100895639003081479280957567999090933827097577003001843810304⟩,
  ⟨"x167_3",2087693,0,486119350122426034486714513505619844920000,4760687905660524391642024378710697753026507839428507693657966335514163324839698698522049826771907379200⟩,
  ⟨"x82_3",2081473,0,89946071969313097209155716816373936762500,3086691814854790160505340065407592615134998850174976⟩,
  ⟨"x229_3",2072120,0,531276410925178620365514735341303905920000,4760687905660524391642024378710697753026507839428507693657966335514163324859505739150615911170226257920⟩,
  ⟨"x111_3",1960501,0,631287825209401405704822927858895839000000,281206965253059654167469397660633982831461924379857229137128269831533565901905860325337492382671699968⟩,
  ⟨"x106_3",1925994,0,614854064808838794743240614311567279000000,281206965253059654167469397660633874991675255777298050469067921753010871368183450634472131267020193792⟩,
  ⟨"x76_3",1925982,0,493809732144595827949001241314006646000000,1067993517960455041197510853084776057710148511695383969718326595289805996773813801862697620340736⟩,
  ⟨"x93_3",1882296,0,582526944143539967935583931590851857500000,1238872480834127847789112589578448066256237225526037274629632211059582004385742152727805723655798784⟩,
  ⟨"x90_3",1841751,0,79585144492607739490668919592787018000000,6032861972989230408477067913066161585523847961803299345085403879822979902175033267240843791474003582831106965109576040448000⟩,
  ⟨"x87_3",1836828,0,85429832895255804482754951457273999200000,743687964889029673820904721536867419806955268334816371695229894683706515140850264054698991212363449307393611957947070414848⟩,
  ⟨"x56_3",1824305,320209560,0,36695977855841144185773134324833391052745039826692497979801421430190766017416390754420411036520353374404608⟩,
  ⟨"x141_3",1815337,0,14553215802615392366875369802779441004862336,5293703032300439101674739393514565073262103779019187353691974633776331007277485978564118706337426108147959898930422493479168⟩,
  ⟨"x79_3",1801589,316222380,0,2993155353253689176481146537402947661410046773821440⟩,
  ⟨"x207_3",1797624,0,77675919621043121664958234896066846400000,5325503786328946049960326135997179635379870822382043242682128536404303212963211047987735569518726271599640576⟩,
  ⟨"x67_3",1788799,313977420,1861243315653004064935577418339562500,19701003098197239606139780790676777716758911996294375654867285530980016902084403497100897750308742718849189138137088⟩,
  ⟨"x210_3",1717407,0,16861359440930793822408835194594775713234816,661701531259770326099329287825771792796987109412488525162856460113540953141815603512930833269607387526787969099314885558400⟩,
  ⟨"x277_3",1710271,0,608690698134914955910534120944594097920000,4760696449608668075282353958797522431234966250246597120269046123680594613708698300769966876420995022848⟩,
  ⟨"x208_3",1692875,0,16860300700375409491574825393061820887234816,736344691798220027519070701391483854789330167486458267330617707138544048465787260989822838844938181380836617533589028992⟩,
  ⟨"x37_3",1686982,0,432532643771598575803779561961404235800000,1201492707705511921347199709720373064464021293825617183095210904399998595751684096364211012108288⟩,
  ⟨"x220_3",1686245,0,294949347390403052520190292379084220920000,4760687905660524391642024378710697753026507839428507693657966335514163324819891657893483742373521391616⟩,
  ⟨"x26_3",1616969,0,88965012157635710375445040533409321680000,1926780364908941491848221190544566786678412544836258985616574197891674477745405952⟩,
  ⟨"x110_3",1611689,0,767486472275272432978160866675670574000000,1238872480834127847789112589578448066256237225526037274629632211059582024192782781293890122039689216⟩,
  ⟨"x6_3",1610186,0,69578997478226501616023266362398060062500,356811923176489970264571492506497768264564736⟩,
  ⟨"x28_3",1609690,284196800,141978443132101164238226909944474875000000,62165404551336408481568597615445936052604565634681423649458036724964719923449399611392⟩,
  ⟨"x45_3",1600533,0,117266321992435341452007572080406914560000,4759457577127833947434564846207944091008496681623630261662476839548057726257842008934364673202166169600⟩]
def items3_140 : Items := [
  ⟨"x35_3",1580772,0,405299907592758560770848212698450200000000,286458184172037105881500174932568805621920226333397250898847656389300206760973271125983232⟩,
  ⟨"x77_3",1527750,0,391702425180823574536541103860222658000000,18791943339869806182932292975751446104503693794311121184403651737138575019842317394758806274048⟩,
  ⟨"x276_3",1524546,0,423684062076815812776716393185031655000000,281206965253059654167469397660633874991675255777298050469067921753010871348376410005906046868634206208⟩,
  ⟨"x50_3",1448390,0,4492318685917342482122474648245591500000,286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319139040588759040⟩,
  ⟨"x17_3",1438521,0,368824917959973072417125489177313628875000,445162639367991364289541753116868141683096528705027711811903363634692096⟩,
  ⟨"x11_3",1436934,0,368421524031319316980837333640477614560000,56159703890782933830613195872609151961928661307693456100203429888⟩,
  ⟨"x145_3",1383309,0,14534548785928015393223252127097719434862336,5371079746420769866484311877766264698605788049084784906687771461604547053795029684829758371545382149558495897763420041117952⟩,
  ⟨"x89_3",1359604,0,58751737206865616255964221808065472000000,5293703032300439101674739393514565073262103779019187353691974633776331007277485978564118706337426108147959898930422493478912⟩,
  ⟨"x289_3",1337433,0,431147994456274079793528231195858955920000,4760687905660524391642024378710697753026507839428507693657966335514163324839698698522049826771840270336⟩,
  ⟨"x21_3",1334705,0,342206922154092811034292617569506858000000,15378636851831057204693021446466362761762419838405387713721915279708256206848⟩,
  ⟨"x34_3",1305367,0,334686387129346267410141012368233782000000,31828687130226345097944463881396533957994150606393356198251868092289585550208833849131008⟩,
  ⟨"x2_3",1303697,0,41463700377660392502033181696452318950885760,1361129467683753853853498429727072845828⟩,
  ⟨"x15_3",1303649,0,334246514767785021937319484154561116000000,9444732965739290427392⟩,
  ⟨"x165_3",1260372,0,25660217723480808622220879394079265910067008,96553306411558185953593045833258345976294956597264⟩,
  ⟨"x40_3",1248044,219061800,2424177516714941492411018913121875000,17498005798264095394980017817382682689019951529541523866591894480236494970289792203889267516305833984⟩,
  ⟨"x265_3",1210241,0,576316469543249451011636645549134950000000,1238872480834127847789112589578448066256237225526037274629632211059582004385742152727805723653701632⟩,
  ⟨"x88_3",1188869,0,51373105658180803456226578334112366000000,661701531259770326099329287825771792796987109412488525162856460113540953141815600725337683453279494834823185018269697310720⟩,
  ⟨"x273_3",1175734,0,559882709142686840050054332001806390000000,1238872480834127847789112589578340226469568622966858606569284132536887470663332461862444608002195456⟩,
  ⟨"x85_3",1164337,0,50314365102796472622216776801157540000000,736344691798220027519070701391483854789330167486458267330617707138544048465787260989822838844938181380836617533589028864⟩,
  ⟨"x48_3",1136135,0,291298419200927522538510725271980574000000,4479489484355608421114884561136888556243290994469299069799978201927583742399935972018887155339986206720⟩,
  ⟨"x52_3",1135838,0,49081068488142969207871749217786050000000,4701672162779646598802182852475011987483205145328270777025504372091060190667143180192690518461086066429394944⟩,
  ⟨"x23_3",1133969,199038780,2186729062420432010607067004696812500,31727032451024637546058449892380486751795975798385514548020303837782826696048640⟩,
  ⟨"x25_3",1117052,0,20431852497967884433035788566963636800000,14474011154664524427946373126085988481658748083205070504932198000997731205120⟩,
  ⟨"x144_3",1108010,0,213814237732876109852053820715581091500000,8543948143683640329580086824786048245079420648605279140136244953983432432572881631537362387337216⟩,
  ⟨"x27_3",981735,0,42423492575783163155462790462983566437500,17074238310577696912378083165441084140411778858856695011004675359119074901790556160⟩,
  ⟨"x47_3",935985,0,239977991724251097827004010069323331920000,4760687905660524391642024378710697753026507839428507693657966335514163324819891657893483742373454282752⟩,
  ⟨"x86_3",927576,0,40084720519488642603846546126343902000000,5371079746420769866484311877766264698605788049084784906687771461604547053795029684829673300953651914942630054111562099064832⟩,
  ⟨"x123_3",921497,0,21692918883042572322463399242109893581016960,3533694129556768659166595001485837031654967793751389031970664231232077856⟩,
  ⟨"x41_3",921313,0,30809350636671065041617686400596207990827392,17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430600⟩,
  ⟨"x13_3",916587,0,235008209273831590762218628053729487440000,13532629479409598490682466557351650552978019759007454284326379716608⟩,
  ⟨"x49_3",900775,0,8320921256215127420953788536182000000000,286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765711081472⟩,
  ⟨"x7_3",805758,0,25626908342018751526570707220603564983427008,3017201622380399188557216539416232718313126363152⟩,
  ⟨"x43_3",774286,0,368712706410663858083530110875270766000000,1238872480834127847789112589578340226469568622966858606569284132536887450856291833296360209616207872⟩,
  ⟨"x78_3",751382,0,192650621361286526938740631878406113840000,2291665473376296847052001399460550432739342726566096653735854204973211874420488305100455936⟩,
  ⟨"x46_3",750260,0,54971355666151954693186282309760889000000,280104795942524464564953566460250386100540260243762017639775248283374605959970079167811156232581939200⟩]
def items3_175 : Items := [
  ⟨"x36_3",675348,0,173155972664536784760887753096871924000000,133499189745056880149688856635597007162669032647290798121690100488889042346299855721503855214592⟩,
  ⟨"x19_3",675266,0,21571233999681812496725978312230734629016960,3533694129556768659166595001485837031654967793751237916243212402585239584⟩,
  ⟨"x14_3",672055,0,6210474600290516923947286041716907500000,107839786668602559178668060348078522694548577690162289924414443094016⟩,
  ⟨"x53_3",661786,0,28594851132900152457086485678280796400000,5325503786328946049960326118891445876529623904848748769318681285056434918277461724338583084933397862607224832⟩,
  ⟨"x4_3",594470,0,18906965754172229008103655998456554798264484,21778071482940061661655974884429258555456⟩,
  ⟨"x5_3",528538,0,16809986335272613018952608616260663347234816,47389083546877574175763401329377768200208512⟩,
  ⟨"x1_3",455733,0,14494464065408526750619405580971375532862336,95704415696513942849074108340184809728⟩,
  ⟨"x81_3",454614,0,33309381462057095650172173475700926640000,93538959284563198684797945865781012248254595727360⟩,
  ⟨"x42_3",435955,0,207603763132585592928106534673864184000000,8543948143683640329580086824786048245079420648605279140136244953983432432572881631537362385240064⟩,
  ⟨"x44_3",401448,0,191170002732022981966524221126535624000000,1093625362391505962186251113558810682676584715446606218212885303204976519406728590177840986897514496⟩,
  ⟨"x20_3",246231,0,121684883360759825737420929879158952000000,3533694129556768659166595001485837031654967793751389031970664231232077824⟩]
def items3 : Items := [items3_0, items3_35, items3_70, items3_105, items3_140, items3_175].flatten
def items4_0 : Items := [
  ⟨"x282_4",8002741,0,1148557517144634730106751759215377566400000,558147857515649187637554118630751684574248937612184579117670969149019224017861720457875554304⟩,
  ⟨"x237_4",6763472,472698800,586439642517415393531945162521086172400000,554073785562980215465017227253932930042052902070558834152124317617253800271121677924924653568⟩,
  ⟨"x153_4",6698787,461278400,586439642517415393531945162521086172400000,554073785562980215465017227253932928252098110339200647589574989905692671738381036958544560128⟩,
  ⟨"x314_4",6122384,1097022740,882415309728846450265735592079761145550000,132101484671575733246815454234325278033289297367867044721549568772851467634485284047872⟩,
  ⟨"x152_4",6062070,348863800,586440312243451306732681762198722267250000,554073785562980215465017254319191887071295091704133762292876258121009018597718112416588365824⟩,
  ⟨"x295_4",6056373,0,26405530015303930218966835952155222309267008,36666647574020749552832022391368806902422629645199984585952414430176516731267716705754808336⟩,
  ⟨"x163_4",5833760,0,24114532760439862041973560309155802700000,609210569872362745271624537485763623981984851577094717537804295922397480359289070962595122377944920604672⟩,
  ⟨"x156_4",5819066,0,753695442861524066936747838431197750400000,38105367889681240803949308047742275086682662204662788036386689832399455540676397468607164973056⟩,
  ⟨"x257_4",5716050,0,743751916230573036580816872131442435910000,554073785562980215465017227359670255033361799964999524246669659732954889554102545812612448256⟩,
  ⟨"x247_4",5708601,1017648880,535941949297171213393202488722732136950000,2521728396569246669585858566409191283525103313309788586748690777877899764688602650243709704739776147856037649982685696⟩,
  ⟨"x270_4",5649595,0,729373674971328009979609272604402972000000,37583886679739612365864585951502892209007435479107894427834116788028050760004479648189317644288⟩,
  ⟨"x261_4",5594875,0,20951885116225578121998084011795953200000,609210569872362745271624537456815601672655802721201971285632318959079984192878929952730726375966638391296⟩,
  ⟨"x121_4",5554248,0,26391866428955590550406398976075865222627008,36666647574020749552832022391368806902422442572990406230378884358517929047041200744241823760⟩,
  ⟨"x104_4",5550173,986252640,348142572722748136932789161597054449212500,132101484671575733246815056517159323933196100732249190283805444527610506428442919045120⟩,
  ⟨"x260_4",5533164,0,824502630083942668164961571283563713440000,37175906568104371074399133813471151442685309483010194855851215171162776552222629507941531648⟩,
  ⟨"x158_4",5499373,970934600,141687059954179951832602170804850000,521481209941628438084722096232800809229175908778479680162852279553275271461289047846044041216⟩,
  ⟨"x119_4",5495597,970267800,494982059926695872696556681486437500,7770675568902916283678272662406782129497508205181982322515616761647475539459910402048⟩,
  ⟨"x234_4",5451590,976828380,785732086206128023380622749944243019875000,132101484671575733246815454234325278033289297367867044721549568772851465382685470364672⟩,
  ⟨"x147_4",5435271,959617000,405208765059249931937038687151650000,73391955711682288371546268649666782160704050427709506259080889758597735654441019460903800836770791019249664⟩,
  ⟨"x252_4",5364878,947188800,962714450321910334323011627451875000,2521728396569246669585858566409191283525103313309788586748690777877712504796344709123148195026493288568743022009778176⟩,
  ⟨"x174_4",5346679,943976000,0,315216049571155833698232320801148910440637914163723573343586347233965774171977684892287685700054900454867100523036672⟩,
  ⟨"x250_4",5267387,745427320,819236076979865417740234156367747107875000,132101484671582800635074156395504280921781730299634715319510825640275409390238940796928⟩,
  ⟨"x182_4",5094025,666290680,26199228595019363697414722648634915257817008,6179417319330494724869479166472411940463287461741072⟩,
  ⟨"x268_4",5069329,849636840,455813779137013950381303401192663981050000,132101484671575733246815467089829632105211501703563783450850388955197784942647565092864⟩,
  ⟨"x98_4",5051294,0,153227950956666970144032806625674370300000,237172956031727230341882763340685768009020453434908685927934344423861848721334272⟩,
  ⟨"x213_4",4851609,635075000,1607913897182917657634438918509600000,1211857146705761905877018431503924193519532009196649053709123849498973996121531249491047656914756331998854250496⟩,
  ⟨"x125_4",4791618,845977800,43370202852133536792786727120925000,315216049571155833698232320801148910440637914163750533290253497873760441187064704523934878505452426059774900656144384⟩,
  ⟨"x105_4",4776380,849636840,348141361573604836269964730298731999450000,132101484671575733246815467089829632105211501703563783450850388950475418459777919879168⟩,
  ⟨"x164_4",4771127,0,23432641272624450611476816282594105000000,237171146780332897276329270044045007260460246091398285293818996444208067785072640⟩,
  ⟨"x269_4",4768943,0,644377135129424269794452375734815919040000,37175906568104371074399133813471151442302179751787173317649955599635867210594245386254155776⟩,
  ⟨"x235_4",4681400,635075000,0,1211847972711297945590971988220279994275223722926381957968784172921744269558368787005752167252218478418389368832⟩,
  ⟨"x178_4",4680856,0,742243369581737734945315792243039188400000,36666647574020749552832022391368806902422442384593710793192180058824181079707842741719269376⟩,
  ⟨"x243_4",4603866,221154200,282150667775146696766637665602056542700000,300163852576827240652305379185411989881199325093017311222933233695828444362899456⟩,
  ⟨"x173_4",4599942,0,7788196302954364977932371543670956000000,609210569872362745271624537456815601672655802721201971285632318959079984192878929952730726375966638129152⟩,
  ⟨"x204_4",4591900,666290680,26185565008671024028854285672555558171177008,6179417319330494724869479166472411940463285314257424⟩]
def items4_35 : Items := [
  ⟨"x212_4",4588645,810142200,669726035913200736599677636094850000,521481209941628438084722123304641786277657714312032671596382625269968903651581410849186643968⟩,
  ⟨"x303_4",4547538,432810840,22291785595493926051665291497674903153791960,132101484671582800635074156395504280921781730299634715319510825644997775873108586006560⟩,
  ⟨"x256_4",4533924,432810840,22239189208414830079393620105216852730191960,132101484671582800635074156395504280921781730299634715319510825791391136842067587631136⟩,
  ⟨"x287_4",4453111,745427320,707273349522067107700058758839159781475000,132101484671575733246815042858185947731778758625571405383923323093607425722389092112384⟩,
  ⟨"x215_4",4435951,783183600,0,315216049571155833698232842282358852069075998885846877985372624891680086204649281274588437115299535013661345239269376⟩,
  ⟨"x236_4",4380891,582019000,7634173707793366543527515437025000,10822084221421823514114726590282247110296516713059226868903018828431543600327346538926859068869187526865232855040⟩,
  ⟨"x188_4",4328014,635075000,0,1211930538661473588165389977768716594224964022174352442052474040755426247924384262456395323960331602271141888000⟩,
  ⟨"x242_4",4313123,509656200,336206285332503688314458898396700556350000,315216049571155833698232320801148910440637914163723573343586347233965774171977684891679213411945350342147583472828416⟩,
  ⟨"x217_4",4307595,760521800,0,315216049571155833698232842282358852069075998885846877985372624891680086204649281275237474222616388467086919792066560⟩,
  ⟨"x251_4",4307310,472698800,157311814507069292237511052875271684160000,112319397017317188619223050636188785220085619220117829742407712768⟩,
  ⟨"x272_4",4293119,221154200,19094761339808176737309894066300968080000,9403344325559293197604365704950023974966410290656541554051008744182120381334286281158427457700821205881192448⟩,
  ⟨"x254_4",4289099,351358200,1733107425717106101601997032392400000,2521728396569246669585858566409191283525103313309788586748690777877899577005531059430754533009310475761549200968384512⟩,
  ⟨"x124_4",4254589,432810840,22184113177930516937553952826780971172191960,132101484671582800635074156395504280921781730299634715319510825640275409390238940792864⟩,
  ⟨"x154_4",4233970,0,16326336457485497064041188765484846700000,35835915874844867368919313660241888782843604285024436603407086075666761337167868945090484100413498933248⟩,
  ⟨"x246_4",4220633,666290680,549605535645510881953639464802089223590000,6173571312781171113196664427141546808384663731569152⟩,
  ⟨"x286_4",4194942,221154200,119704293090030366023656932166925093600000,9403344325559293197604365947783637312433938488654833400287512835231535470195236996727534671756511425075347456⟩,
  ⟨"x222_4",4160162,745427320,599600931958657993588720087945227799875000,132101484671575733246815042858185947731778758625571405383923323088885059239519446898688⟩,
  ⟨"x196_4",4151034,603828600,0,9476736281270975485975911939388223239426620506017662113583195131244981527617228098722679759085271375968993280⟩,
  ⟨"x180_4",4122910,221154200,19093153425910993819652259627382458480000,277045079045916627699999327299666757832996591470888938645322157944687233206463758336⟩,
  ⟨"x302_4",4094987,432810840,730525670809617890339436482792705810375000,132101484671582800635074156395504280921781730299634715319510825796113503324937232844800⟩,
  ⟨"x33_4",4086106,0,586439642517415393531945162521086172400000,554073785562980215465017227253932928252098110339200647589574989905692671443233127381145223168⟩,
  ⟨"x185_4",4019154,595830600,18923724370961297854742295950304131295676984,2521728396569246669585858566409191283525103313309788586748690777871726194089837330770185901951687393284203525294784576⟩,
  ⟨"x284_4",4000679,355788400,2694575133616056586432330064446725000,9476736281270975485975911973599690757127114341084251060310089633940718116988727300618122327529549121481342976⟩,
  ⟨"x301_4",3995032,243402000,31041330885695238864628893676322656152377392,34996011596528190789960035634827481095161018133169960535944282189545049918853275587136100157989322760⟩,
  ⟨"x218_4",3990846,416826000,157312273713157643048871709610356263510000,7770675568902916283790167022521438023457492220282197542515774129347867249167738863616⟩,
  ⟨"x283_4",3981927,0,396027102379713241041819857204155792350000,9476736281270975485975911973599690757071900370309926550010611587042501913369118111928109187254270590369923072⟩,
  ⟨"x168_4",3981153,221154200,409859707111425820629357349507106876000000,63021653818803672424832001887619154597702396497785436070728564557429669447598080⟩,
  ⟨"x227_4",3980001,221154200,396025431295951416790868714554119391075000,9476736281270975485975911939451214135916506545553760219128443306218944195655728010696640583867870737627873280⟩,
  ⟨"x172_4",3962353,0,426186106738775959026692046483709614375000,237172956031727230341882763340685768009020453434908844384863845085716387251421184⟩,
  ⟨"x309_4",3941933,0,659763555435713862156922393163779046750000,9476736281270975485975911939391930395478394986562445368100635858146630170850430600997971982999437211395424256⟩,
  ⟨"x114_4",3920250,0,16824886332114472951200834087243078861234816,12065723945978460816954135826132323171047695923606598690170807759645959804350066629259852682861161839815207233264098060796032⟩,
  ⟨"x32_4",3916635,0,562117874627219336574806596694291394000000,36666647574020749552832022391368806898974321571638911538274226432996653370841980375664689152⟩,
  ⟨"x115_4",3914812,0,16830941871919638759099830826255345421234816,1488667054717102801936637402659736345551075389566047355146875119045683354092709043484880563470513211515244286160878335688832⟩,
  ⟨"x318_4",3893154,0,16824886580083831810030628349835196754834816,12065744119805633370927492513000854444577964124433105168479501749172182778159613635831685228504985921548562987329981492756608⟩,
  ⟨"x245_4",3886418,434319800,336207842034030878525813427053423078125000,315216049571155833698232320801148910440637914163723573343586347233965774171977684892003731965603481921026659652206592⟩]
def items4_70 : Items := [
  ⟨"x249_4",3863130,312616480,22142505984892111652508507263081334604516960,124330809102679884351396308768210205295212102943426157234503576152435517449446939955232⟩,
  ⟨"x233_4",3854605,0,31332199480492160601118724922726200764097152,10588697189539921657644306746615131652461372410934789319140364597230932338365980472503718166032144324937051617371190015820160⟩,
  ⟨"x315_4",3854423,0,515729106103375050258822294079703590875000,9403344325559293197604365704950025784217804623722095047347649504930680588677797157160006733991982261075968000⟩,
  ⟨"x297_4",3852497,221154200,515727435019613226007871151429667189600000,9173994463960286046443283644201053559680603332649233636317337978286770505973282073742137066507596206178304⟩,
  ⟨"x271_4",3841556,221154200,119704974542501739912653793019383879075000,9476736281270975485975911973599692566323294703375480043307252347791062120712628354106806201069960156099379200⟩,
  ⟨"x292_4",3815652,432810840,675449640325304748499769204356824252375000,132101484671582800635074156395504280921781730299634715319510825644997775873108586006528⟩,
  ⟨"x108_4",3812232,0,3995604931803197235113358304066800000,10753961181737483807382285573623324412418473581675859623961526796049533786175058308960015800949072092377917646329210925481984⟩,
  ⟨"x140_4",3802038,432810840,622853253246208776228097811898773828775000,132101484671582800635074156395504280921781730299634715319510825791391136842067587631104⟩,
  ⟨"x198_4",3773871,509656200,209104932249128664228941795811965785550000,405648192073328556542454052945920⟩,
  ⟨"x96_4",3771450,0,19095442792279550626306754918759753555000,9476736281270975485975911973599690757071900370309926550010611587042501913369117795015459120973548179876216832⟩,
  ⟨"x244_4",3758062,411658000,336208702546590680850914864716823757850000,315216049571155833698232320801148910440637914163750533290253497873760441187064704523326406217342875947074075303608320⟩,
  ⟨"x248_4",3721712,221154200,263739668883794986950417804837460273600000,9403344325559293197604365704950025784217804623722095047347649504930680588677796840249170065664053830662225920⟩,
  ⟨"x8_4",3718508,666290680,535941949297171213393202488722732136950000,6173571312781171113196664427141546808384661584085504⟩,
  ⟨"x29_4",3706906,664211900,534273231988158240028819127039388182775000,132101484671349576822523821040138615953194203797841126782749489546211899788920015029248⟩,
  ⟨"x142_4",3674523,0,25663288378829618201127621761909215513267008,2521728396569246669585858566409191283525103313309788586748690777877905611408775820229131647442389308190957032349630480⟩,
  ⟨"x255_4",3658180,0,173124386064796153206744789901819927480000,9521375811321048783284048757421395506053015678857015387315932671028326649639783315784661641737763028992⟩,
  ⟨"x132_4",3646931,355788400,157485859647346502465957135491298207650000,73391955711682288371546268649666783051029329163692234838164395992334019020634076870921444803353546143563776⟩,
  ⟨"x304_4",3642020,221154200,138795838602044176925651557355389042480000,3857267885924871435015550145906052347156689936525329028373758118568014151862452224⟩,
  ⟨"x294_4",3620444,0,25986322021158782580288649631633740583667008,63657374260452690195888927762793071029056946515192582334265730898006190486762466907783184⟩,
  ⟨"x219_4",3605908,348863800,157312943439193556249608309287992358360000,521481209941628438084722123305066871607178100333359631256122248439667354885597364161219657728⟩,
  ⟨"x59_4",3597065,635075000,0,1211847972711297945590971988216485719095095345834742383932019487557208318700845077003304803287807951727998533632⟩,
  ⟨"x274_4",3591497,221154200,1607913897182917657634438918509600000,9403344325559293197604365947783635503182544155589279906990872074482975262851726437637396526703086114344796160⟩,
  ⟨"x148_4",3583795,312616480,22087429954407798510668839984645453046516960,124330809102679884351396308768210205295212102943426157234503576001319789997618293116960⟩,
  ⟨"x291_4",3552734,0,14507315779728583770188132483041308446462336,12065723945978460816954135826132323171047695923606598690170807759645959804350066534481876665630407569945134496773476959912192⟩,
  ⟨"x288_4",3547296,0,14513371319533749578087129222053575006462336,12064271430422036930872454371598071476868385464098132251944840513757905690062682061312617090598563430290912990484644593926400⟩,
  ⟨"x94_4",3546268,0,14872782765609125084479765944251204234062336,10587406064600878203349478787029130146524207558038374707383949267552662014554971962703422424617887085042597490459845716869376⟩,
  ⟨"x24_4",3537309,0,7106304815138953547435627517109258300000,237171146780332897276329270044045007260460246091398285293818996444208067785007104⟩,
  ⟨"x101_4",3535926,0,2267956442318558393244120880286400000,12076073119317981005286116189688866492075282947604422062530824386598345368647680905832229288068847461034590880310194197233664⟩,
  ⟨"x201_4",3526063,0,340315551160238599448012299868378393200000,37583886679739612365864585951502892209010835703589190618738599370494675908197430564084229603328⟩,
  ⟨"x127_4",3522703,432810840,567777222761895634388430533462892270775000,132101484671582800635074156395504280921781730299634715319510825640275409390238940792832⟩,
  ⟨"x169_4",3441919,0,41506503273741224442528805730765917067685760,1487375929778059347641809443073734839613910536669632743390459789367413030281700528109397982424726898614787223915825421352964⟩,
  ⟨"x102_4",3436605,0,17190353686499894861369372871260740473234816,1333752235859060840530638939208086906621561242822800422685729547179467470581245578376212668981034803276812220220492291768448⟩,
  ⟨"x97_4",3430716,0,26002808305144501139874802003339840643827008,572916368344074211763000349865137611291736972722098289419770771655385083656416949121843216⟩,
  ⟨"x225_4",3427644,553441800,107673628712552414774163102192254431362500,13658973376201417342106677784899882121443447815923592931049472⟩,
  ⟨"x61_4",3420085,603828600,0,73391955711682288371546268649666782160704050427709506259080889758597735654440385635603686722070042667646976⟩]
def items4_105 : Items := [
  ⟨"x258_4",3409632,0,435444506272853257633364598547539134640000,4646988321013046384299891726683893933394673571657275353505347370670399863423684948642496512⟩,
  ⟨"x311_4",3409509,0,17190353934469253720199167133852858366834816,11801688895944074413661818090795015206897483506289810585983872840439678584998939300498102475685822852642201191046266749056⟩,
  ⟨"x58_4",3408750,601827200,0,9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384300837994957373440⟩,
  ⟨"x80_4",3374785,595830600,962714450321910334323011627451875000,2521728396569246669585858566409191283525103313309788586748690777871726194089837330770185901951687393284203525294784512⟩,
  ⟨"x293_4",3371335,411658000,100347566087712314462265764994764760815000,315216049571155833698232320801148910440637914163750638602545166430947139105092388193718160293231010048667252856717312⟩,
  ⟨"x191_4",3370048,221154200,265824331317661199702596476836571696000000,63021653818803672424832001887619154597702396497785436070124101647622354860244992⟩,
  ⟨"x316_4",3360618,0,16824886337224899745365891006613538428434816,10588697189539921657644306746615131652461372410934789319140364597230932338365980472503718166032144324937051617371190015819904⟩,
  ⟨"x116_4",3358908,0,306483358392778134587399240544585138700000,237172956031727230341882763340685768009020453434908685928538807333669163308744704⟩,
  ⟨"x187_4",3351248,0,282150730945011338099931173813174434375000,237172956031727230341882763340685768009020453434908844384259382175909072664068096⟩,
  ⟨"x231_4",3349489,0,429640555800832004994957650499383897440000,37583886679739612365864585951502892209010883599920849227089034741653858945047805629078253338624⟩,
  ⟨"x117_4",3347348,0,2609440869286208444920730467695200000,12065723945978460816954135826132323171047695923606598690170807759645959804350066623684666383228506054431277665102007684300800⟩,
  ⟨"x126_4",3341910,0,6058149246035094107441659742734255200000,1488667054717102801936637402659736345551075389566047355146875119045683354092709037909694263837857426131314717998787959193600⟩,
  ⟨"x149_4",3330828,0,515728179641949241230161520493243866750000,9476736281270975485975911939391930395478394986562445368100635858146630170850430600997367520089629896808071168⟩,
  ⟨"x155_4",3320252,0,2857410228145038239183322585588800000,12065744119805633370927492513000854444577964124433105168479501749172182778159613635831685228504985921548562987329981492756480⟩,
  ⟨"x92_4",3316154,0,14818546224880499092124798350809289640462336,10587406064600878203349478787029130146524207558038374707383949267552662014554971957128236166523606167937288950541725974135040⟩,
  ⟨"x57_4",3296556,582019000,7634173707793366543527515437025000,10822084221421823514114726590248098633675361319234470702572136660150720042609633148904852136002606620718510637056⟩,
  ⟨"x166_4",3284945,0,236717966045480588543997061415747402480000,9521375811321048783284048757421395506053015678857015387315932671028326649659590356413227726136081907712⟩,
  ⟨"x91_4",3281703,0,14507315757818556936126335756213589598062336,10588697189539921657644306746615131652461372410934789319140364597230932338365980472503718166032144324937051617371190015820032⟩,
  ⟨"x151_4",3273809,0,315969631298201623939829900131076483600000,572916368344074211763000349865137611243846481361048491772232902901164115734066355792510976⟩,
  ⟨"x209_4",3250978,0,396026420927241867152822996351697006875000,9403344325559293197604365704950023974966410290656541554051008744182120381334286598069868588938556950345416704⟩,
  ⟨"x160_4",3249052,221154200,396024749843480042901871853701660605600000,9173994463960286046443283644199244308286270267095740339676577229726563162462722983603992013082285475627008⟩,
  ⟨"x267_4",3238111,221154200,2289366368556806654495291377295075000,9476736281270975485975911973599690757071900370309926550010611587042501913369117795016668056016534845368827904⟩,
  ⟨"x179_4",3213666,0,310165680826180371301422952082921246400000,37583886679739612365864585951502892209007770718536153095011857214030497853532405205653402943488⟩,
  ⟨"x214_4",3210984,0,659762873983242488267925532311320261275000,9173994463960286046443283584915503870174711275780889311869129157412538357165313284935391144648759243177984⟩,
  ⟨"x200_4",3179119,0,249402507489225226767607599179935206520000,9521375811321048783284048757421395506053015678857015387315932671028326649679397397041793810534533955584⟩,
  ⟨"x310_4",3172040,0,16824886678709326713015942683223125837234816,1323584626964093637958868757468325047366388026263535355103958825963088670569554266172358565017618865401396436212761499795584⟩,
  ⟨"x74_4",3134695,553441800,1211149143300662824431298322449762500,13658973376201417342106677784899882121438725449440723285835776⟩,
  ⟨"x161_4",3131244,312616480,526170029723490349342984969763255703100000,124330809102679884351396308768210205295212102943426157234503576152435517449446939955200⟩,
  ⟨"x120_4",3118319,0,25972658434810442911728212655554383497027008,63657374260452690195888927762793071028869874305614226760735659239418506260246505394798608⟩,
  ⟨"x296_4",3110607,221154200,119704293090030366023656932166925093600000,9403344325559293197604365704950025784217804623722095047347649504930680588677796840248565602754246516074872832⟩,
  ⟨"x135_4",3110439,0,19378448716841354745308309699644885701801984,392005286692921109910397843571755685249088⟩,
  ⟨"x259_4",3097235,0,405294635938795029486775250762081987840000,4646988321013046384299891726683893933394673754344980019868212146053632700503726138452869120⟩,
  ⟨"x313_4",3069828,0,2289366368556806654495291377295075000,9476736281270975485975912216433302285288034235242664902950474917343356794886557951494428189975813088339820544⟩,
  ⟨"x138_4",3058747,0,2636461322914435298566928646110800000,12065723945978460816954135826132323171047695923606598690170807759645959804350066534481706524446947100713402809469761075806208⟩,
  ⟨"x305_4",3056545,0,172486724634191859821042630515342118560000,9518915154255667894869129692415888182016993363247260523324953679096115452555298099125861515201103265792⟩]
def items4_140 : Items := [
  ⟨"x143_4",3053309,0,6058176266488722334295305940912670800000,12064271430422036930872454371598071476868385464098132251944840513757905690062682061312446949415102961059181303180928709820416⟩,
  ⟨"x195_4",3052281,0,365469622341864228726932028138541898400000,10587406064600878203349478787029130146524207558038374707383949267552662014554971962703422424617887085042597490459845716869120⟩,
  ⟨"x253_4",3040501,0,19094761339808176737309894066300968080000,9403344325559293197604365704950023974966410290656541554051008744182120381334286281157218522657834539851710464⟩,
  ⟨"x183_4",3038575,221154200,19093153425910993819652259627382458480000,3857266076673477101949996652609411586408129729181818469283619973514588841131900928⟩,
  ⟨"x285_4",3020198,0,14507315536869651705523395139819650120062336,10752670056798440353087457614037322906481308728779445012205111466371263462364049793584533718363784198820912923011805616275712⟩,
  ⟨"x290_4",3015668,348863800,100347522717509462328728972208037639890000,521481209941628438084722123304641786277657714312032671596382625269968903393326989419206410240⟩,
  ⟨"x60_4",3012039,531786400,0,10822084221421823514114726590005265022147145185369537964219196796820419187728115710016026185014049447316866203648⟩,
  ⟨"x278_4",3010374,243402000,157485755353021507073882797988263516350000,34996011596528190789960035634827481095161018133169960535944282189545049918853275587136100157989322752⟩,
  ⟨"x51_4",3000152,0,0,35835915874844867368919313631293866473514555429131690351235109112349265170757727935226088098435216457728⟩,
  ⟨"x232_4",2992046,0,25925671401178915815611675134501455440307008,4583330946752593694104002798921100865862002444961488638433202352825668594455282106247413776⟩,
  ⟨"x299_4",2930857,0,690795199022233231945392420909523664800000,10443787964605519486125745504432058115538923649528930247826414550717002705540980364279808⟩,
  ⟨"x69_4",2886692,509656200,147416321036990828045199037463950000,324518553658721874846665047801856⟩,
  ⟨"x197_4",2871058,0,676700678857592211205240561935947243200000,10349173339520188331980363556543321027587023997823372360016626952385564297614376925708190948683911854076045879140188946432⟩,
  ⟨"x263_4",2870292,0,19093153425910993819652259627382458480000,277041373699061033581745773028146479819945286831379638147271686366955993320285798400⟩,
  ⟨"x113_4",2856223,0,25806196526204264181918140436084992789267008,63657374260452690195888927762793067916175379131355838793873331998939480669577907561037840⟩,
  ⟨"x134_4",2851909,312616480,471093999239177207503317691327374145100000,124330809102679884351396308768210205295212102943426157234503576001319789997618293116928⟩,
  ⟨"x317_4",2838975,0,14818546593385379688001703673617055464862336,10752488492353887367327247432220541444708894921340886707426865560635256698078126734438035075273635640771009238750907269644544⟩,
  ⟨"x266_4",2837788,0,463040668405210958096238360201252587200000,8454495018966372917504216511844774755137099046339539378064558638318106171998069453750272⟩,
  ⟨"x199_4",2836607,0,365470211795650055206777967340247200800000,11801688895944074413661818090795015206897483506289810585983872840439678584998939300498102475685822852642201191046266748928⟩,
  ⟨"x308_4",2829511,0,150573871863747248835877251031645206880000,9521375811321048783284048757421395506053015678857015387315932671028326649639783315784661641737695920128⟩,
  ⟨"x177_4",2822167,0,311233081613238236371964434696627304800000,10587406064600878203349478787029130146524207558038374707383949267552662014554971957128236166523606167937288950541725974134784⟩,
  ⟨"x170_4",2805884,0,312996087469909662104859870693862681520000,9521375811321048783284048757421395506053015678857015387315932671028326649699204437670359894932852834304⟩,
  ⟨"x228_4",2801131,0,13665319455765385666538578076389479040000,2521728396569246669585858566409191283525103313309788586748690777877899582714521830254594057242454353523500951627890688⟩,
  ⟨"x159_4",2787716,0,2614551296080373501840100927262400000,10588697189539921657644306746615131652461372410934789319140364597230932338365980472503718166032144324937051617371190015819776⟩,
  ⟨"x103_4",2768789,0,291170799191881951126739630819393698520000,9521392899217336150564707917595044862469932500493194240538092247361189227407493081223344867633650466816⟩,
  ⟨"x99_4",2747803,0,162447982599013513660638367874049958700000,237172956031727230341882763340685768009020453434908685927934344423861848721391616⟩,
  ⟨"x190_4",2746135,355788400,1086661236433138928797891145937125000,9476736281270975485975911939388223239426620506017662113583195131244981527617228732547979872623229897040461824⟩,
  ⟨"x189_4",2728535,0,409859770281290461962650857718224767675000,30757273703662114409386042892932725523524839676969232054713037510297748766720⟩,
  ⟨"x186_4",2727383,0,396025494465816058124162222765237282750000,9476736281270975485975911939391928586227000653496891874803995097398069963506920041907229375036204586077519872⟩,
  ⟨"x224_4",2708427,432810840,455814495304097324348255135934304944375000,132101484671575733246815042858185947731778758625571405383923323093607425722389092108288⟩,
  ⟨"x211_4",2679640,0,258622624638880216331817215607279755800000,2402985415411023842694399419440746128928042587651234366190421808799997500988304227097195910791168⟩,
  ⟨"x10_4",2677366,472698800,0,52006768674824804297248864713372892457646732106256055533568⟩,
  ⟨"x262_4",2669648,0,257659126704631192176864082140757808550000,27072266062378002191554879951093270131145668912969713262848167116800⟩,
  ⟨"x226_4",2653851,416826000,107672417563409114111338670893931981600000,7770675568902916283678271858937760000002370434200936151934315505268345095748765876224⟩,
  ⟨"x194_4",2645411,0,255319011318334859262855402998791340240000,4646988321013046384299891726683893933394667725650726029893674555931067817699985607501021184⟩]
def items4_175 : Items := [
  ⟨"x68_4",2612681,461278400,0,521481209941628438084722096232800809229175908778479680162851955034721613034562106360349065216⟩,
  ⟨"x122_4",2599879,0,515727498189477867341164659640785081275000,9173994463960286046443283584915503870174711275780889311869129157412538357165313284330928234841444655824896⟩,
  ⟨"x157_4",2599138,0,2956035723048023553516710514671200000,1323584626964093637958868757468325047366388026263535355103958825963088670569554266172358565017618865401396436212761499795456⟩,
  ⟨"x307_4",2596472,0,70654815805930297500957449488788140360000,9519188560596265771359676255194277884687662509426122174879506900421916696640583939859132285551526281216⟩,
  ⟨"x171_4",2594723,0,20951885116225578121998084011795953200000,609210569872362745271624300314616843649087575247824673492797035462151388961003777143598678169877135785984⟩,
  ⟨"x280_4",2585268,0,249515060846313606624448454950636103040000,37583886679739612365864585951502892209010500470189626205550833482082332035706177244956565962752⟩,
  ⟨"x176_4",2557324,0,353185245770648324413718819507014609600000,572916368344074211763000349865137611291736784325402852233066471961637116323058946599288832⟩,
  ⟨"x139_4",2526211,0,2393602390849770561223706987784400000,10752670056798440353087457614037322906481308728779445012205111466371263462364049793584533718363784198820912923011805616275456⟩,
  ⟨"x193_4",2507162,221154200,1607913897182917657634438918509600000,9403344325559293197604365704950023974966410290656541554051008744182120381334286281158427457700821205344321536⟩,
  ⟨"x109_4",2489921,0,25912007814830576147051238158422098353667008,4583330946752593694104002798921100865861815372751910282859672281167080910228766144734429200⟩,
  ⟨"x192_4",2467168,221154200,263738060969897804032760170398541764000000,62992705796494343375976109141366982620739079001619025929416468706524033871511552⟩,
  ⟨"x3_4",2466070,0,454725308594507212476348072352381858000000,43556142965880123323902245561625036718080⟩,
  ⟨"x70_4",2459987,434319800,713096238765334273392464363215775000,315216049571155833698232320801148910440637914163723573343586347233965774171977684891963167146396178580161172963590144⟩,
  ⟨"x112_4",2434702,0,362171188495710521208488587063466890720000,9521392899217336150564707917595045078149505837698312597874212943518234616509600221705066237562061848576⟩,
  ⟨"x100_4",2422834,0,18923723408246847532831961627292503843801984,714015851639672861639052792416624153246826560⟩,
  ⟨"x72_4",2415478,432810840,348142077740688210236916465040372962775000,132101484671575733246815042858185947731778758625571405383923323088885059239519446894592⟩,
  ⟨"x202_4",2395554,0,354764379172566386463991902333321173520000,9521392899217336150564707917595044862469932500493194240538092247361189227427300121851910952031969345536⟩,
  ⟨"x131_4",2363287,243402000,30883845431256657421412868477870045096377392,34996011596528190789960035634765365378039903059083047733183788960472989938103704329207774482813419528⟩,
  ⟨"x73_4",2360902,416826000,0,7770675568902916283678271858937760000002370434200936151934315500545978612879120662528⟩,
  ⟨"x216_4",2354098,0,25792532939855924513357703460005635702627008,63657374260452690195888927762793067915988306921777483220343260340351796443061946048053264⟩,
  ⟨"x229_4",2350450,0,226851993288176322396740060309760485920000,9521375811321048783284048757421395506053015678857015387315932671028326649679397397041793810534466846720⟩,
  ⟨"x167_4",2345811,0,211164178641648099784774689667308703320000,9521375811321048783284048757421395506053015678857015387315932671028326649659590356413227726136147968000⟩,
  ⟨"x240_4",2338879,0,1607913897182917657634438918509600000,9403344325559293197604365947783635503182544155589279906990872074482975262851726437636187591660099448315314176⟩,
  ⟨"x71_4",2331631,411658000,713096238765334273392464363215775000,315216049571155833698232320801148910440637914163750533290253497873760441187064704523285841398135572606067851126636544⟩,
  ⟨"x241_4",2313610,0,545312774283159542754755222865388863675000,315216049571155833698232320801148910440637914163723573343586347233965774171977684891435824496701235149155037104570368⟩,
  ⟨"x82_4",2299006,0,1733107425717106101601997032392400000,2521728396569246669585858566409191283525103313309788586748690777877899577005531059430754533009310475725520403949420544⟩,
  ⟨"x175_4",2244927,0,323035375436590096267129471721557462800000,63657374260452690195888927762793071028869868596623455936896135006274628462265959863812096⟩,
  ⟨"x111_4",2201663,0,282252132437893569873568785520609824200000,562413930506119308334938795321267965662923848759714458274256539663067131788956440179250421466486800384⟩,
  ⟨"x76_4",2184682,0,210853268544586598911598637888324980150000,2135987035920910082395021706169552115407742819919994577908981606540899802180595282320369351917568⟩,
  ⟨"x106_4",2162515,0,274845323114749435129072100790464107000000,562413930506119308334938795321267749983350511554596100938135843506021742706656340326095135936394297344⟩,
  ⟨"x181_4",2139738,0,25843412140676710882392029355460930915267008,3496198559213132074501886341778310522413821927658356752⟩,
  ⟨"x312_4",2127803,0,501517847663242101391321859354614047200000,10443787964605519486125745504432058115538923649528930247806132150784757592034066510643200⟩,
  ⟨"x95_4",2125090,0,290157021935292637523358051779100292000000,30757273703662114409386042892932725523524839676810775729675285463073806090240⟩,
  ⟨"x206_4",2123488,0,17190352332466712766772493244201542084434816,10349173339520188331980363556543321027587023997823372360016626952385564297614466128518760810966272207975392680929061240960⟩,
  ⟨"x150_4",2118446,0,21891047130674141869156703640176479767416960,233223812550746731504995270098065244089227874387581929145643196313596067872⟩]
def items4_210 : Items := [
  ⟨"x205_4",2117430,0,265824394487525841035889985047689587675000,30757273703662114409386042892932725523524839676969231450250127702983161413632⟩,
  ⟨"x93_4",2115299,0,269526309247276691983645939875618279100000,2477744961668255695578225179156896132512474451052074549259264422119163993916203834031048148520009728⟩,
  ⟨"x306_4",2034734,0,273763317046219827542167798646342969600000,497323236409786643018100541495641313529800633581975898996852608095309106290621591584768⟩,
  ⟨"x90_4",2034231,0,1255407687191611565293671269306400000,12065723945978460816954135826132323171047695923606598690170807759645959804350066534481684924492015595830468122605031520206848⟩,
  ⟨"x87_4",2028793,0,6056795212852999510562032683535866400000,1487375929778059347641809443073734839613910536669632743390459789367413030281700528109397982424726898614787223915825421352960⟩,
  ⟨"x56_4",2015186,355788400,405208765059249931937038687151650000,73391955711682288371546268649666782160704050427709506259080889758597735654441019460903800255524964111745024⟩,
  ⟨"x55_4",1996434,0,396024813013344684235165361912778497275000,9173994463960286046443283584913694618780378210227396015228368408852331013654754194192783181416133925273600⟩,
  ⟨"x141_4",1995682,0,14507314155816015982699661866562273315662336,10587406064600878203349478787029130146524207558038374707383949267552662014554971957128236083446856431380046894053784706613504⟩,
  ⟨"x79_4",1990093,351358200,0,2521728396569246669585858566409191283525103313309788586748690777877712504082328857483475333387440496296163688094629888⟩,
  ⟨"x207_4",1985493,0,2289366368556806654495291377295075000,9476736281270975485975911973599690757071900370309926550010611587042501913369117795015459120973548179339345920⟩,
  ⟨"x67_4",1975964,348863800,669726035913200736599677636094850000,521481209941628438084722123304641786277657714312032671596382625269968903356433501271787307008⟩,
  ⟨"x277_4",1940120,0,268620284990833046755872091949218977920000,9521392899217336150564707917595044862469932500493194240538092247361189227407493081223344867633583357952⟩,
  ⟨"x281_4",1915008,0,451360860053472036378513318144506983200000,8454495018966372917504216511844774755137099046339539378064558647980067995949363560972288⟩,
  ⟨"x37_4",1913579,0,184687490829476602972758967021401367400000,2402985415411023842694399419440746128928042587651234366190421808799997191503294405752127186010112⟩,
  ⟨"x220_4",1890377,0,125020084459914760076654879283206507720000,9521375811321048783284048757421395506053015678857015387315932671028326649639783315784661641737761980416⟩,
  ⟨"x210_4",1886019,0,16824885076706785759589268793571809554834816,1323403062519540652198658575651543585593974218824977050325712920227081906283631207025861001925216882595639486295099630944384⟩,
  ⟨"x208_4",1858923,0,16824885324676144618419063056163927448434816,1472689383596440055038141402782967709578660334972916534661235414277088096931574521979479524190403248277560259184643014784⟩,
  ⟨"x162_4",1856063,221154200,119702685176133183105999297728006584000000,62992705796494343375976109141366982620739079001619025928812005796716719284158464⟩,
  ⟨"x136_4",1839111,0,21835971100189828727317036361740598209416960,233223812550746731504995270098065244089227874387581778029915744484949229600⟩,
  ⟨"x110_4",1828428,0,345845712418578005210821057034537299200000,2477744961668255695578225179156896132512474451052074549259264422119164013723244462597132546903900160⟩,
  ⟨"x146_4",1814459,0,14818545212331743965177970400359678660462336,10328999512347634358623676688012047497318823171316894051322637426162590488067364778710073321263315768683817392512627114240⟩,
  ⟨"x35_4",1793103,0,173059750816129926043209623958266815200000,572916368344074211763000349865137611243840452666794501797695312623857908611274007889575936⟩,
  ⟨"x26_4",1785957,0,19093153425910993819652259627382458480000,3853560729817882983696442381089133573356825089672517971233148395783348954953940992⟩,
  ⟨"x6_4",1778465,0,0,713972295496706981515729480466872886915760128⟩,
  ⟨"x45_4",1767803,0,48104301604881393130089910618613419760000,9518915154255667894869129692415888182016993363247260523324953679096115452515684017868729346404331290624⟩,
  ⟨"x28_4",1744684,312616480,251458854217969783351803622904854837100000,124330809102672816963137195230891872105209131269362847298916073449929439846898799218688⟩,
  ⟨"x77_4",1732960,0,167255800344108673404802675910111578000000,37583886679739612365864585951502892209007387588622242368807293089683432970029377728524954107904⟩,
  ⟨"x276_4",1707081,0,188701228933016095420952290406361911400000,562413930506119308334938795321267749983350511554596100938135843506021742686849299697529051538008309760⟩,
  ⟨"x203_4",1637613,0,25829748554328371213831592379381573828627008,3496011487003553718928356270119722838187305966145372176⟩,
  ⟨"x17_4",1631745,0,157485454438581443216025198452611056000000,945539249510307238878561553131952486985801929187380736989128775822213120⟩,
  ⟨"x11_4",1629944,0,157312273713157643048871709610356263510000,112319395227362396887864864073639457508524490392247293597137764352⟩,
  ⟨"x264_4",1616529,0,262384755456723331590154974589272319440000,4583330946752593694104002798921100865861815184355214845672967981473332942895408142211874816⟩,
  ⟨"x50_4",1599790,0,7788196302954364977932371543670956000000,609210569872362745271624300314616843649087575247824673492797035462151388961003777143598678169877135523840⟩,
  ⟨"x30_4",1571826,0,370476093316001648479100481059815364400000,10443787964605519485263027211083237642109579166744302066249743519592052715721717585018880⟩,
  ⟨"x83_4",1550586,0,365468609793109101780104077688930918400000,10349173339520188331980363556543321027587023997823372360016626952385564297614376925537966688473706065102302087483037319168⟩]
def items4_245 : Items := [
  ⟨"x145_4",1518503,0,14507314524320896578576567189370039140062336,10742159492841539732968623755532529397211576098169569813375542923209094107590059369659516410783765352888023569575075012149504⟩,
  ⟨"x289_4",1517142,0,188613664440599195413907150797133982720000,9521375811321048783284048757421395506053015678857015387315932671028326649659590356413227726136080859136⟩,
  ⟨"x21_4",1513985,0,146121646141528016596597179108565112000000,30757273703662114409386042892932725523524839676810775125212375655759218737152⟩,
  ⟨"x89_4",1501695,0,1012548755126946827950449610980000000,10587406064600878203349478787029130146524207558038374707383949267552662014554971957128236083446856431380046894053784706613248⟩,
  ⟨"x34_4",1480706,0,142909880482071697896620276172809668400000,63657374260452690195888927762793067915988301212786712396503736107207918645081400517066752⟩,
  ⟨"x15_4",1478757,0,142721562698979374629946420351544286800000,862718293348820473429344482784628181556388621530743052361054818402304⟩,
  ⟨"x65_4",1426431,0,336207989450351915516641472252460542075000,315216049571155833698232320801148910440637914163723573343586347233965774171977684891354694858286628467459248099426304⟩,
  ⟨"x2_4",1413126,0,41500446478528371443018243698082381201285760,2722258935367507707706996859454145691652⟩,
  ⟨"x137_4",1386560,0,274711175505520565991181346858400866000000,233223812550746731504995270098065244089227874387581929145643196313596067840⟩,
  ⟨"x40_4",1378629,243402000,300914440063857857599535652460350000,34996011596528190789960035634765365378039903059083047733183788960472989938103704329207774482813419520⟩,
  ⟨"x165_4",1375517,0,25663286645722192484021520159912183120867008,193106612823116371907186091666516691952587765710864⟩,
  ⟨"x265_4",1372994,0,259701618236844665502701246650435103600000,2477744961668255695578225179156896132512474451052074549259264422119163993916203834031048148517912576⟩,
  ⟨"x64_4",1359031,0,320319105706231583466291939849708300400000,8454495018966372917504216511844774755137099046339539378064558638308661439032330163322880⟩,
  ⟨"x273_4",1333846,0,252294808913700530758204561920289386400000,2477744961668255695578225179156680452939137245933717213138568265073774911616103980875762618425409536⟩,
  ⟨"x84_4",1320472,0,311232069064483109425136484247016324800000,10328999512347634358623676688012047497318823171316894051322637426162590488067364778688805673330757114717356479548141600768⟩,
  ⟨"x88_4",1313117,0,1354033182094596879627059198388800000,1323403062519540652198658575651543585593974218824977050325712920227081906283631201450674702292561097211709918133009254449152⟩,
  ⟨"x48_4",1288742,0,124382423029310466690952719896728698800000,8958978968711216842229769122273777112486581988938598139599956403855167484760257862780642141883200438272⟩,
  ⟨"x85_4",1286021,0,1602002540953426673889651316282400000,1472689383596440055038141402782967709578660334972916534661235414277088096931574521979479524190403248277560259184643014656⟩,
  ⟨"x52_4",1254544,0,1607913897182917657634438918509600000,9403344325559293197604365704950023974966410290656541554051008744182120381334286281157218522657834539314839552⟩,
  ⟨"x23_4",1252618,221154200,0,62990896545100010310422615844726221872178871658108466838673860743291408553607168⟩,
  ⟨"x144_4",1236887,0,103375594515309500933561188339431088300000,17087896287367280659160173649572096490158841297210558280272489907966859913385606121553625176080384⟩,
  ⟨"x25_4",1233818,0,16326336457485497064041188765484846700000,237171146780332897276329270044045007260460246091398285293818996444208067785064448⟩,
  ⟨"x184_4",1214550,0,263738124139762445366053678609659655675000,1809251394333065553493296640760748560207343510559090742617186604662172680192⟩,
  ⟨"x18_4",1107225,0,219635145021207424151514068422519308000000,233223812550746731504995270098065244089227874387581778029915744484949229568⟩,
  ⟨"x27_4",1084335,0,0,276982088149371527689688904683822031611124412599230830178483484083943941797373280256⟩,
  ⟨"x47_4",1061708,0,102469570258865855705787340413031787120000,9521375811321048783284048757421395506053015678857015387315932671028326649639783315784661641737694871552⟩,
  ⟨"x13_4",1039704,0,100346852991473549127992372530401545040000,27065258958819196981364933114703301105956039517978015080505340329984⟩,
  ⟨"x86_4",1024516,0,1381053635722823733273257376804400000,10742159492841539732968623755532529397211576098169569813375542923209094107590059369659346269600304883656291882271359128043520⟩,
  ⟨"x123_4",1011221,0,21671411985652934445005189571753960459416960,7067388259113537318333190002971674063309935587502626948213876633817317408⟩,
  ⟨"x49_4",994933,0,13163688813271213144065712468124997200000,573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421900800⟩,
  ⟨"x41_4",984658,0,30883845130342217357555010878334392636027392,34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861192⟩,
  ⟨"x66_4",887179,0,209105775854417089106022932004325091550000,81129638414606681713381191188480⟩,
  ⟨"x43_4",878412,0,166150714731967191050084751536187190800000,2477744961668255695578225179156680452939137245933717213138568265073774891809063352309678220039421952⟩,
  ⟨"x7_4",873392,0,25649623059373852815461083183832826034227008,6034403244760798377114433078832465436626252726288⟩,
  ⟨"x78_4",852308,0,82259260502204933219645779040524525040000,4583330946752593694104002798921100865478685453132193307471708409946423601267024020524498944⟩]
def items4_280 : Items := [
  ⟨"x46_4",828669,0,22550514201048904370867538870174720600000,560209591885048929129907132920500772201080520487524035279550496566749211919940158335622312465096769536⟩,
  ⟨"x36_4",766061,0,73935133809403613359058248585878388400000,266998379490113760299377713271194014325338065294581596243380200977777775207589890097938985648128⟩,
  ⟨"x9_4",764221,0,180125494954518398370509195548747794400000,3496011298606858281741651970425974870853947963622817792⟩,
  ⟨"x14_4",742305,0,9824691010432026480944693225183175500000,215679573337205118357336120696157045389097155380324579848828884090880⟩,
  ⟨"x19_4",731886,0,21616335955168621303165522293318078901416960,7067388259113537318333190002971674063309935587502475832486424805170479136⟩,
  ⟨"x53_4",730949,0,681452471373888996860852458785475000,9476736281270975485975911939388223239371406535243337603283717084346765323997619226945316666067228954898464768⟩,
  ⟨"x4_4",644369,0,18923723408246847532831961627292503843801984,392005286692921109909807547761396979597376⟩,
  ⟨"x22_4",611105,0,144035375793764620926760872670535180000000,1809251394333065553493296640760748560207343510400634417579434557438230003712⟩,
  ⟨"x54_4",603445,0,119702748345997824439292805939124475675000,1809251394333065553493296640760748560207343510559090138154276797347585327104⟩,
  ⟨"x5_4",572902,0,16824883722673603664992389166512611166034816,94778167093755148351526802658755536400416896⟩,
  ⟨"x31_4",555977,0,131041754347240452912221378294798682800000,497323236409786643018100541495641313529800633581975898996852608085864373324882301157376⟩,
  ⟨"x81_4",502125,0,13663586348339668560436976079357086640000,187077918569126397369595891731562024496507043971072⟩,
  ⟨"x42_4",494582,0,93550903504877474452616495114247912800000,17087896287367280659160173649572096490158841297210558280272489907966859913385606121553625173983232⟩,
  ⟨"x1_4",493987,0,14507313143267260855752833916112662335662336,191408831393027885698148216680369619200⟩,
  ⟨"x44_4",455434,0,86144094181733339708119810384102195600000,2187250724783011924372502227117621365353169430893212436425770606409953019006416551789597575409041408⟩,
  ⟨"x12_4",292949,0,107673133730492488078290405635572944925000,4722368734669458898944⟩,
  ⟨"x20_4",279335,0,55076030484313141839667278435881558000000,7067388259113537318333190002971674063309935587502626948213876633817317376⟩]
def items4 : Items := [items4_0, items4_35, items4_70, items4_105, items4_140, items4_175, items4_210, items4_245, items4_280].flatten
def items5_0 : Items := [
  ⟨"x169_5",3709370,0,41534983747163926484902403192188300951085760,5444517870735015415413993718977161854980⟩,
  ⟨"x2_5",1510285,0,41534246095641642075944748452859678814685760,5444517870735015415413993718908291383300⟩,
  ⟨"x301_5",4337716,267742200,30946116912578644109827722616291004988532392,69992023193056381579920071269654962190322036266339921071888564379090099835230633316769576809018687496⟩,
  ⟨"x131_5",2535438,267742200,30946116514642931264808530544741971901892392,69992023193056381579920071269530730756079806118166095466367577920945979873731528579844788415828590600⟩,
  ⟨"x41_5",1041193,0,30944924110590651210424679647965895275667392,69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722376⟩,
  ⟨"x295_5",6787272,0,25753750251010132488814442479682338467427008,73333295148041499105664044782737613804845259290399969171904828860333689468829978625155530768⟩,
  ⟨"x121_5",6243000,0,25753750251010132488814442479682338467427008,73333295148041499105664044782737613804844885145980812460757768717016514100376946704277045264⟩,
  ⟨"x182_5",5451835,726862560,26391003431046978945272376942832210152492008,12358834638660989449738958332944823880926572775997968⟩,
  ⟨"x204_5",4907563,726862560,26391003431046978945272376942832210152492008,12358834638660989449738958332944823880926570628514320⟩,
  ⟨"x294_5",3980039,0,25700007706818055972838758800688374955387008,127314748520905380391777855525586142058113893030385164668531461718639947926567947075584016⟩,
  ⟨"x142_5",3969692,0,25670513380669559609543745126697814248387008,12358834638660989470508145767084134395048559167143952⟩,
  ⟨"x97_5",3780813,0,25700007937979251882337016099392056441867008,1145832736688148423526000699730275222583473945444196578839541543156026481810540646469992464⟩,
  ⟨"x120_5",3435767,0,25700007706818055972838758800688374955387008,127314748520905380391777855525586142057739748611228453521471318401464579473536026197098512⟩,
  ⟨"x232_5",3285968,0,25700007465357121396181152939722899761747008,9166661893505187388208005597842201731724004889922977276866404705651335860744990903259627536⟩,
  ⟨"x113_5",3113167,0,25670513622130494186201350987663289442027008,127314748520905380391777855525586135832350758262711677587746663920507708883819545793396752⟩,
  ⟨"x109_5",2741696,0,25700007465357121396181152939722899761747008,9166661893505187388208005597842201731723630745503820565719344562334160492291958982381142032⟩,
  ⟨"x216_5",2568895,0,25670513622130494186201350987663289442027008,127314748520905380391777855525586135831976613843554966440686520603332340430787624914911248⟩,
  ⟨"x181_5",2344586,0,25700007465357121396181152939722899761747008,6992397118426264149003772683556619864236023135757926416⟩,
  ⟨"x203_5",1800314,0,25700007465357121396181152939722899761747008,6992022974007107437856712540239444495782991214879440912⟩,
  ⟨"x165_5",1477714,0,25670513380669559609543745126697814248387008,386213225646232743814372183333033383905173383938064⟩,
  ⟨"x7_5",933442,0,25670513380669559609543745126697814248387008,12068806489521596754228866157664930873252505452560⟩,
  ⟨"x303_5",4951896,472157280,22172708951535976404841354153267355772121960,264202969343165601273518306124402391817896837485146884473226294262532888593971527288864⟩,
  ⟨"x256_5",4928125,472157280,22158509058962731641673617481222974824641960,264202969343165601273518306124402391817896837485146884473226294408926249562930528913440⟩,
  ⟨"x124_5",4619564,472157280,22150997914078798580605954520582187933961960,264202969343165601273518306124402391817896837485146884473226294257810522111101882075168⟩,
  ⟨"x249_5",4211220,341036160,22028534188562530268751486162139952284616960,248661618205359768702792617536420410590424205886852314469007152078197443721150909648928⟩,
  ⟨"x148_5",3902659,341036160,22021023043678597207683823201499165393936960,248661618205359768702792617536420410590424205886852314469007151927081716269322262810656⟩,
  ⟨"x150_5",2346605,0,21690487854174471575034061861464736312416960,466447625101493463009990540196130488178455748775163631617695214884221878304⟩,
  ⟨"x136_5",2038044,0,21682976709290538513966398900823949421736960,466447625101493463009990540196130488178455748775163480501967763055575040032⟩,
  ⟨"x123_5",1090796,0,21658712939297414499457238322646577987496960,14134776518227074636666380005943348126619871175005102780700301438987796512⟩,
  ⟨"x19_5",782235,0,21651201794413481438389575362005791096816960,14134776518227074636666380005943348126619871175004951664972849610340958240⟩,
  ⟨"x185_5",4346476,655413660,19004613204554042974091491924514381470254484,784010573385842219819615095593163777638464⟩,
  ⟨"x135_5",3485836,0,19000304649701947108085254517920026991881984,784010573385842219820205391333152664846400⟩,
  ⟨"x100_5",2616417,0,18939135080275353171112189654190411637561984,784010573385842219819615239637982035574848⟩,
  ⟨"x4_5",688672,0,18939135080275353171112189654190411637561984,784010573385842219819615095522793959194688⟩,
  ⟨"x114_5",4240607,0,16838587228793848065134524326763996000194816,21153791001287955166461289857048673274508949854856999017108761448780985319561963077556430656406190148180460180642750877663360⟩]
def items5_35 : Items := [
  ⟨"x115_5",4234713,0,16838587228793848065134524326763996000194816,11155817781750044478641209581946825502359680⟩,
  ⟨"x318_5",4211237,0,16846843276631167145560901294123949258354816,21153791001287955166461289857048673274508949854856999017108761448780985319561963077556430157945691728837007841715120452403328⟩,
  ⟨"x233_5",4161952,0,31357715195305605809206608741635497542937152,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806273910857985036085537891273802776960⟩,
  ⟨"x102_5",3794491,0,16927219823500901890345875388347919714074816,20657999024695268717247353376024094994637646342633788102645274852325180976134740707410468243925434155903841847618268299392⟩,
  ⟨"x311_5",3765121,0,16912152446249377237821109490347687742874816,20657999024695268717247353376024094994637646342633788102645274852325180976134740707409969783427014812451502920004888690816⟩,
  ⟨"x316_5",3634001,0,16838587228793848065134524326763996000194816,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806273910857985036085537891273802776704⟩,
  ⟨"x310_5",3429594,0,16838587228793848065134524326763996000194816,11150373430032808936340279701203782549373056⟩,
  ⟨"x206_5",2371155,0,16935475871338220970772252355707872972234816,20657999024695268717247353376024094994637646342633788102645274852325180976134740707409803629927541697967389943950554955904⟩,
  ⟨"x210_5",2035628,0,16859858776088694324563048212973398889874816,11150373263879309463225795588227848474722432⟩,
  ⟨"x208_5",2006258,0,16852309795152204343507004543004498040434816,11150372765418811043882343249300252274983040⟩,
  ⟨"x5_5",612292,0,16868114823926013404989425180333352148034816,11150372599265311570767859136324180761378944⟩,
  ⟨"x94_5",3914557,0,14578970617608930638386189362214691245182336,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806149295733380200222453159224454152448⟩,
  ⟨"x291_5",3843441,0,14524594485032794942018187663752050324822336,21153791001287955166461289857048673274508949854856999017108761448780985319561963066406398007200800569647096192974236847964416⟩,
  ⟨"x288_5",3837547,0,14519127966511757744072084414871501542742336,21153791001287955166461289857048673274508949854856999017108761448780985319561963066411839866615544015230764379078921499443456⟩,
  ⟨"x92_5",3653533,0,14570089439723018649450012208078214746062336,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963433591568796677710984345079014334923008⟩,
  ⟨"x91_5",3549660,0,14519127966511757744072084414871501542742336,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806273910857985036085537891273802776832⟩,
  ⟨"x285_5",3266205,0,14519127966511757744072084414871501542742336,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963433840799045887382710514542838154264832⟩,
  ⟨"x317_5",3136301,0,14597230016618528056264212674303906084982336,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963432594647799839024079667223667601834240⟩,
  ⟨"x141_5",2155694,0,14519127966511757744072084414871501542742336,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963433508492046941153742288591073067401472⟩,
  ⟨"x146_5",2025790,0,14597230016618528056264212674303906084982336,20657999024695268717247353376024094994637646342633788102645274852325180976134729557377528269911777672192656471155049234688⟩,
  ⟨"x145_5",1638462,0,14546268543407267150886284881097192881662336,21153791001287955166461289857048673274508949854856999017108761448780985319561963066406395348744808999815350385359944354365696⟩,
  ⟨"x1_5",527951,0,14546268543407267150886284881097192881662336,340282366920938463463374607431801766144⟩,
  ⟨"x247_5",6131109,1113356580,736376240278203832551843904467818397867500,12347142625562342226393328854283093652798121260876288⟩,
  ⟨"x246_5",4518393,726862560,720490050377419335728631816134395904105000,12347142625562342226393328854283093616769325315654144⟩,
  ⟨"x8_5",3974121,726862560,720490050377419335728631816134395904105000,12347142625562342226393328854283093616769323168170496⟩,
  ⟨"x314_5",6543242,1196752080,1186266329834159080439094812143943102397500,264202969343151466497000901802044386040911971621611543277303780598520502325508892003328⟩,
  ⟨"x234_5",5826337,1065630960,1056291459433957707516963493060920562372500,264202969343151466493630908468650556066578594735734089443099137545702930765370940724224⟩,
  ⟨"x29_5",3961722,724594800,718245125045899013799539192385704590172500,264202969342699153645047642080277231906388407595682253565498979092423799577840030057472⟩,
  ⟨"x104_5",5979100,1080943260,470733034737766904753127125721570995500000,264202969343151466497000106367712477840725578350375834401815532108038579878239789910016⟩,
  ⟨"x250_5",5701944,813193440,837842454053375835933803459251612809345000,264202969343165601273518306124402391817896837485146884473226294257810522111101882079232⟩,
  ⟨"x268_5",5472747,930665880,491774790382762237113959710224662518735000,264202969343151466497000927513053094184756380293005020735905420958490769896013855459328⟩,
  ⟨"x105_5",5140415,930665880,470063752925584412878560077539494680575000,264202969343151466497000927513053094184756380293005020735905420953768403413144210245632⟩,
  ⟨"x287_5",4778467,813193440,827778576633496584592379553118622322585000,264202969343151466497000079049765725437890894137020264602051289235310052018446862915584⟩,
  ⟨"x302_5",4478222,472157280,529018302006428027519441751902351565985000,264202969343165601273518306124402391817896837485146884473226294413648616045800174127104⟩,
  ⟨"x222_5",4446135,813193440,806067539176318760356979920433454484425000,264202969343151466497000079049765725437890894137020264602051289230587685535577217701888⟩]
def items5_70 : Items := [
  ⟨"x292_5",4169661,472157280,521507157122494966451778791261564675305000,264202969343165601273518306124402391817896837485146884473226294262532888593971527288832⟩,
  ⟨"x140_5",4145890,472157280,507307264549250203284042119217183727825000,264202969343165601273518306124402391817896837485146884473226294408926249562930528913408⟩,
  ⟨"x127_5",3837329,472157280,499796119665317142216379158576396837145000,264202969343165601273518306124402391817896837485146884473226294257810522111101882075136⟩,
  ⟨"x224_5",2913852,472157280,489732242245437890874955252443406350385000,264202969343151466497000079049765725437890894137020264602051289235310052018446862911488⟩,
  ⟨"x72_5",2581520,472157280,468021204788260066639555619758238512225000,264202969343151466497000079049765725437890894137020264602051289230587685535577217697792⟩,
  ⟨"x161_5",3428985,341036160,377332394149048830361910800134161187800000,248661618205359768702792617536420410590424205886852314469007152078197443721150909648896⟩,
  ⟨"x134_5",3120424,341036160,369821249265115769294247839493374297120000,248661618205359768702792617536420410590424205886852314469007151927081716269322262810624⟩,
  ⟨"x28_5",1864615,341036160,338046334388058693717424300675215972200000,248661618205345633926274390461783744210418262538725694597832146899858879693797598433280⟩,
  ⟨"x98_5",5506177,0,17075006354179238879886210302595807460000,474345912063454460683765526681371536018040906869817371855566457392820040148983808⟩,
  ⟨"x164_5",5171259,0,36876906805196801177087222538020663120000,474342293560665794552658540088090014520920492182796570587637992888416135570071552⟩,
  ⟨"x24_5",3833967,0,17074769527652438823153898219172530660000,474342293560665794552658540088090014520920492182796570587637992888416135570006016⟩,
  ⟨"x163_5",6323010,0,40553853354505077780701924440098111500000,1218421139744725490543249074971527247963969703154189435075608591844794960718578141925190244755889841094656⟩,
  ⟨"x261_5",6064091,0,36718111855362626098191449941128382280000,1218421139744725490543249074913631203345311605442403942571264637918159968385757859905461452751933276471296⟩,
  ⟨"x173_5",4985718,0,20751716076960715426768600121249979040000,1218421139744725490543249074913631203345311605442403942571264637918159968385757859905461452751933276209152⟩,
  ⟨"x154_5",4589053,0,28256886368802395945971765570598068340000,71671831749689734737838627320483777565687208570048873206814172151333522674335737890180968200826997784576⟩,
  ⟨"x51_5",3251761,0,8454749091258033592038441251749935880000,71671831749689734737838627262587732947029110858263380702470218224698530341515455870452176196870432899072⟩,
  ⟨"x171_5",2812330,0,28263362764104592506153008689378446400000,1218421139744725490543248600629233687298175150495649346985594070924302777922007554287197356339754271277056⟩,
  ⟨"x50_5",1733957,0,12296966985702681834730158869500043160000,1218421139744725490543248600629233687298175150495649346985594070924302777922007554287197356339754271014912⟩,
  ⟨"x243_5",5051592,243269620,38202858608218099909982849313615019897500,600790873510603746086305042310858731393811730124697026244188093477750993978458112⟩,
  ⟨"x172_5",4387116,0,60704736987587524710951739961051805580000,474809080420403725465459810621406287649453986808480092568653779167334194342854656⟩,
  ⟨"x116_5",3702692,0,43387318062929356554614441438786196460000,474345912063454460683765526681371536018040906869817371856170920302627354736394240⟩,
  ⟨"x187_5",3693926,0,37119793028729330567002934924537018380000,474809080420403725465459810621406287649453986808480092568049316257526879755501568⟩,
  ⟨"x99_5",3009502,0,19802374104071162410665636402271409260000,474345912063454460683765526681371536018040906869817371855566457392820040149041152⟩,
  ⟨"x25_5",1337292,0,19802137277544362353933324318848132460000,474342293560665794552658540088090014520920492182796570587637992888416135570063360⟩,
  ⟨"x213_5",5258573,698582500,52507410565547355195127981413806752647500,2575176942011508134380815474926009658249012416094692244756348695221988477264898615622921284334783581671949205504⟩,
  ⟨"x235_5",5074077,698582500,37248415297370323910602263666859582207500,2575176942011508134380815474925883676455922216074071399524659242778244119521582398610020609820757863851437981696⟩,
  ⟨"x236_5",4748366,640220900,36988406343466051439209184279178738527500,21644168442843647028229453180556905670232776671935174589732508286134015298939645656581175227432963828111330377728⟩,
  ⟨"x272_5",4653378,243269620,20973143386610363910359192204940455477500,18788340662190665823115844835149544062506643142902283069522780800208656744551107161989188913239501898009149440⟩,
  ⟨"x286_5",4577288,243269620,38290562311268532066696490727206064597500,18788340662190665823115845320816770737441699538898866761995788982307486922273008434668660461182977891497017344⟩,
  ⟨"x180_5",4468882,243269620,5714148118433332625833474457993285037500,546502070899933450481501200809744179688552694306669119848006954698262315239592820736⟩,
  ⟨"x283_5",4416494,0,86799223973786700202197760488157506840000,20109395865000947013803677670843546140405464576663212996795631971695524321178074728348960735680356056356225024⟩,
  ⟨"x284_5",4336335,391367240,31249025358741061481552140937703957295000,20109395865000947013803677670843082972158943253430167733454553313860543648478630226560179147284275165594255360⟩,
  ⟨"x315_5",4308615,0,124006720705566462925914336826285569920000,18788340662190665823115844835149547681009431809033390056116062321705777159238128438624581306055413076846575616⟩,
  ⟨"x271_5",4194240,243269620,47906936694576588806836182441912320757500,20109395865000947013803677670843549758908253242794319983388913493192644735865095371161470866020795745728331776⟩,
  ⟨"x248_5",4095127,243269620,91381958460556377518164265294289561917500,18788340662190665823115844835149547681009431809033390056116062321705777159238128121713744637727484646432833536⟩]
def items5_105 : Items := [
  ⟨"x96_5",4088015,0,0,20109395865000947013803677670843082972048515311881518712855597220064111241239411849180152848286974030198734848⟩,
  ⟨"x304_5",3977955,243269620,52538019233521152089689742510827604277500,126448579949937951533646502222768716872891237941900455656247869134431201651720192⟩,
  ⟨"x274_5",3892864,243269620,20973143386610363910359192204940455477500,18788340662190665823115845320816767118938910872767759775402507460810366507585987474944709199604802457123815424⟩,
  ⟨"x209_5",3624191,0,106689301780908294769577038304019960800000,18788340662190665823115844835149544062506643142902283069522780800208656744551107478900630044477237642473373696⟩,
  ⟨"x267_5",3509816,243269620,30589517769918420650498883919646711637500,20109395865000947013803677670843546140405464576663212996795631971695524321178074411437519604442620311355129856⟩,
  ⟨"x296_5",3401937,243269620,67797014501698183374215460257774774717500,18788340662190665823115844835149547681009431809033390056116062321705777159238128121713140174817677331845480448⟩,
  ⟨"x313_5",3327501,0,0,20109395865000947013803678156510306028480783041746995418735323880665821004274292162135673134652274589313400832⟩,
  ⟨"x253_5",3295712,0,19890077807121594567379277815862453960000,18788340662190665823115844835149080894149693878120588785582746048577243664612444599731822157083855616315883520⟩,
  ⟨"x183_5",3293531,243269620,35220600308862983933352443988561995157500,126444961447149285402539515629487195375770823254879495932296607556255767278518272⟩,
  ⟨"x263_5",3111216,0,4631082538944563282853560068915283520000,546494197037865312980212397982763588910818671947711856289651062656730162517602598912⟩,
  ⟨"x193_5",2717513,243269620,50479595577040015217878161735509165597500,18788340662190665823115844835149544062506643142902283069522780800208656744551107161989188913239501897472278528⟩,
  ⟨"x240_5",2535198,0,19890077807121594567379277815862453960000,18788340662190665823115845320816303950581961607986065491462472709178953427647324912687342443449156175430549504⟩,
  ⟨"x207_5",2152150,0,29506452190429651307518969530568710120000,20109395865000947013803677670843082972048515311881518712855597220064111241239411849180152848286974029661863936⟩,
  ⟨"x26_5",1935865,0,34137534729374214590372529599483993640000,118571099379011784113736688648896417641748464297615937576404566024103045288296448⟩,
  ⟨"x52_5",1359847,0,49396529997551245874898247346431164080000,18788340662190665823115844835149080894149693878120588785582746048577243664612444599731822157083855615779012608⟩,
  ⟨"x27_5",1175351,0,34137534729374214590372529599483993640000,546375625938486301196098661294114692493176923483414240352074658090706059472314433536⟩,
  ⟨"x49_5",1078373,0,15966395778401910671422849819878403240000,1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843539456⟩,
  ⟨"x252_5",5814792,1041907680,67199416972029702415347297317090874495000,11972621413798767279310428369431405628643360188661760⟩,
  ⟨"x254_5",4648966,386494020,1721292693339899436045026993121041802500,12346765832171467873753916900926469500204101533171712⟩,
  ⟨"x80_5",3657804,655413660,65478124278689802979302270323969832692500,784010573385842219819615095593163777638400⟩,
  ⟨"x228_5",3036250,0,0,12346777250153009521432965367214225060136397723664384⟩,
  ⟨"x82_5",2491978,0,0,12346765832171467873753916900926469464175304514207744⟩,
  ⟨"x6_5",1927745,0,0,696898287454081973172991340135449373442048⟩,
  ⟨"x255_5",3987079,0,0,19042751622642097566568097514842791012106031357714030774631865342056653299279566631567017440466244206592⟩,
  ⟨"x166_5",3591824,0,11469311951537344647995030549653839600000,19042751622642097566568097514842791012106031357714030774631865342056653299299373672195583524864563085312⟩,
  ⟨"x305_5",3339615,0,173401734777006712467340201244760000,19037830308511335789738259384831776364033986726494521046649907358192230905070982116994590861605433507840⟩,
  ⟨"x308_5",3088854,0,0,19042751622642097566568097514842791012106031357714030774631865342056653299279566631567017440466177097728⟩,
  ⟨"x307_5",2814413,0,0,19038377121192531542719352510388555769375325018852244349759013800843833393281167879718264571102984404992⟩,
  ⟨"x45_5",1916188,0,0,19037830308511335789738259384831776364033986726494521046649907358192230905031368035737458692808661532672⟩,
  ⟨"x93_5",2320857,0,46492661666844458867830069140433970660000,4955489923336511391156450358313792265024948902104149098518528844238327972977127196637532998248431616⟩,
  ⟨"x144_5",1350762,0,24371797110278562066270268629995102060000,34175792574734561318320347299144192980317682594421116560544979815933714875011055101586150753566720⟩,
  ⟨"x14_5",804559,0,11916657938214326778974687995920704420000,431359146674410236714672241392314090778194310760649159697657766084608⟩,
  ⟨"x108_5",4132220,0,0,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806606217856931265053763843038889639936⟩,
  ⟨"x117_5",3628315,0,0,21153791001287955166461289857048673274508949854856999017108761448780985319561963066406058057140878577412601044318570124673024⟩,
  ⟨"x126_5",3622421,0,0,5445182484732907873350445622644749369344⟩]
def items5_140 : Items := [
  ⟨"x155_5",3598945,0,8256047837319080426376967359953258160000,21153791001287955166461289857048673274508949854856999017108761448780985319561963077556430157945691728837007841715120452403200⟩,
  ⟨"x199_5",3152829,0,73565217455529172686585163583691742680000,20657999024695268717247353376024094994637646342633788102645274852325180976134740707409969783427014812451502920004888690688⟩,
  ⟨"x159_5",3021709,0,0,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806273910857985036085537891273802776576⟩,
  ⟨"x157_5",2817302,0,0,11150373430032808936340279701203782549372928⟩,
  ⟨"x88_5",1423336,0,21271547294846259428523886209402889680000,664613997892457936451903667721732096⟩,
  ⟨"x85_5",1393966,0,13722566358356278372480216240502040240000,11150372765418811043882343249300252274982912⟩,
  ⟨"x101_5",3832722,0,0,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963436166948038510985488096205331218038784⟩,
  ⟨"x138_5",3315490,0,5466518521037197946103248880548782080000,21153791001287955166461289857048673274508949854856999017108761448780985319561963066406057724833879631183632818366805079752704⟩,
  ⟨"x143_5",3309596,0,0,21153791001287955166461289857048673274508949854856999017108761448780985319561963066411499584248623076767301004471489731231744⟩,
  ⟨"x139_5",2738254,0,0,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963433840799045887382710514542838154264576⟩,
  ⟨"x90_5",2204979,0,6204170043321606903757988209170918480000,21153791001287955166461289857048673274508949854856999017108761448780985319561963066406057392526880684954664592415039976112128⟩,
  ⟨"x87_5",2199085,0,737651522284408957654739328622136400000,5444517870735015415413993718977161854976⟩,
  ⟨"x86_5",1110511,0,27140576895509406814200466225691338920000,21153791001287955166461289857048673274508949854856999017108761448780985319561963066406055066377888061351887010752512586153984⟩,
  ⟨"x195_5",3386606,0,59842651097172894314104947343189702440000,21174449000312650435178537210424697369503587501199632805211406723633310500538097807113806149295733380200222453159224454152192⟩,
  ⟨"x177_5",3125582,0,50961473211260905377927793206713203320000,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963433591568796677710984345079014334922752⟩,
  ⟨"x89_5",1627743,0,0,21174449000312650435178537210424697369503587501199632805211406723633310500538097795963433508492046941153742288591073067401216⟩,
  ⟨"x200_5",3494318,0,173401734777006712467340201244760000,19042751622642097566568097514842791012106031357714030774631865342056653299319180712824149609263015133184⟩,
  ⟨"x103_5",3040986,0,22120864556565896801559800510438868600000,19042785798434672301129415835190089724939865000986388481076184494722378454805082642130100850058827137024⟩,
  ⟨"x167_5",2573861,0,11469311951537344647995030549653839600000,19042751622642097566568097514842791012106031357714030774631865342056653299299373672195583524864629145600⟩,
  ⟨"x111_5",2414523,0,34576003728630132088855381144513266240000,1124827861012238616669877590642535931325847697519428916548513079326134263563057599887076279634117001216⟩,
  ⟨"x106_5",2371290,0,33590176508103241449554831060092708200000,1124827861012238616669877590642535499966701023109192201876271687012043485383602119709341145275142504448⟩,
  ⟨"x220_5",2070891,0,0,19042751622642097566568097514842791012106031357714030774631865342056653299279566631567017440466243158016⟩,
  ⟨"x276_5",1868320,0,22120864556565896801559800510438868600000,1124827861012238616669877590642535499966701023109192201876271687012043485363795079080775060876756516864⟩,
  ⟨"x46_5",898225,0,0,1120419183770097858259814265841001544402161040975048070559100993133498423839880316671244624930126430208⟩,
  ⟨"x188_5",4691029,698582500,3110880567996109320229734067375588567500,2575323725922931498957558567463183010020133196233378169516578448463964882585652061637734673161129368655723757568⟩,
  ⟨"x196_5",4499207,664211460,2958403111877818094028493920707735707500,170416121162526273598730435804526268049058392896708609638796757215602349792117992922389384759789346895008104448⟩,
  ⟨"x309_5",4434261,0,98195134666873411194964894516369193040000,20109395865000947013803677610016575777475207992447398706505051242975682551188119632149811575539139254358638592⟩,
  ⟨"x227_5",4414313,243269620,58375837362845818237658705346666798237500,20109395865000947013803677610135143258351431110430028408560666139120310600798714610002869342894874179324084224⟩,
  ⟨"x297_5",4306434,243269620,95583334094625580961375281684794861317500,126448579949937951533646502222768716872891237941900772568897926191781575558955008⟩,
  ⟨"x149_5",3741071,0,74610190708015217051016089479854405840000,20109395865000947013803677610016575777475207992447398706505051242975682551188119632149207112629331939771285504⟩,
  ⟨"x214_5",3641958,0,118085212473995005762344172332231647000000,7877480570926167419909813573872299231142773644284834991888897257871216220307456⟩,
  ⟨"x160_5",3622010,243269620,78265915169967412805037983162529252197500,126444961447149285402539515629487195375770823254879812844946664613606141185753088⟩,
  ⟨"x186_5",3056647,0,57292771783357048894678790957588796720000,20109395865000947013803677610016572158972419326316291719911769721478562136501098672425255851051156505398083584⟩,
  ⟨"x190_5",2976488,391367240,1742573168311410174033171407135247175000,20109395865000947013803677610008698297014709766576137913530135037540972184783053174537948977278569174339158016⟩,
  ⟨"x122_5",2948768,0,94500268515136811618395367295716859800000,7877480570926167419909813573872299231142773644284834991284434348063901632954368⟩]
def items5_175 : Items := [
  ⟨"x55_5",2264344,0,77182849590478643462058068773451250680000,7873862068137501288802826980590777734022358957263875267333172769888467259752448⟩,
  ⟨"x53_5",792303,0,0,20109395865000947013803677610008698296904281825027488892931178943744539777543834797157922678281268038406766592⟩,
  ⟨"x79_5",2156988,386494020,15886189900784496823212088333422493762500,11972621413014756705924586149611790533050197484765184⟩,
  ⟨"x81_5",544272,0,0,374155837138252794739191783463124048993011940458496⟩,
  ⟨"x197_5",3256702,0,118322520623468471160754968581234027520000,20657999024695268717247353376024094994637646342633788102645274852325180976134740707750169073598216718672821039323582300160⟩,
  ⟨"x83_5",1758863,0,67361047412207565782827175374520824200000,20657999024695268717247353376024094994637646342633788102645274852325180976134740707409803629927541697967389943950546567168⟩,
  ⟨"x282_5",9077605,0,109810774869207142953981677095411487400000,1116295715031298375275108237261503369148497875224369158235341938297980419596381938715365212160⟩,
  ⟨"x237_5",7536817,519968680,58383376572672883108984723036318183835000,1108147571125960430930034454507865872638309274914479195975827481649801744759507306412486164480⟩,
  ⟨"x153_5",7466707,507406240,58328127857846755819687176075333400160000,153914086704665934424073147962311951857022765979763516903177217331013251965090128930648324215404440312927636946944⟩,
  ⟨"x152_5",6776593,383750180,57776505198023062406721094765781808527500,39402006196394479212280148247714739765510669304974085051722435994429130039021796363768248957407271485969550542897152⟩,
  ⟨"x156_5",6548989,0,56068320055763569961658843246751087320000,76210735779362481607898616095484550173365324409325576072773369280205155326071310208088080908288⟩,
  ⟨"x257_5",6435207,0,56067989216196050320692137135972781720000,1108147571125960430930034454719340522620927070703360576164918165881203925668205539548974809088⟩,
  ⟨"x270_5",6356756,0,53743116492578612274256246070217011280000,75167773359479224731729171903005784418014870958215788855668223191462365107540588401319181549568⟩,
  ⟨"x260_5",6250940,0,83236870340572879270697352984524219040000,74351813136208742148798267626942302885370618966020389711702430342306208963165851642000048128⟩,
  ⟨"x158_5",5960567,1068028060,4756341809420295563408637236623256772500,11235728329440613212877487990976460630980938845536128128025588892872001058263827167645687358628432280879884979404800⟩,
  ⟨"x119_5",5956475,1067294580,4754378086831184352575963744588651625000,15541351137805832570726538658207394233328393296241418479235876576112517537323819204608⟩,
  ⟨"x147_5",5891089,1055578700,4700976280189228268061665327842982882500,151627780500335607775614591030211571830052932505442050673138429443344677591201126008505092882214212000408403968⟩,
  ⟨"x174_5",5795068,1038373600,4623276682419437379665710724902534340000,681069833668146759821620126730998012060460336999256255881528118413231714214356081858427181355763372799760908909805568⟩,
  ⟨"x269_5",5384068,0,53742785653011092633289539959438705680000,74351813136208742148798267626942302884604359503574346635299911199252391460500704116036599808⟩,
  ⟨"x178_5",5309558,0,83236870340572879270697352984524219040000,73333295148041499105664044782737613804844884769187421586384360117629018165710230699231936512⟩,
  ⟨"x125_5",5193458,930575580,4143602819817070294042642672362873352500,671065418032343474084127401705570922617764309450168558456828673320649282950985907488943607764304361013149026303868928⟩,
  ⟨"x212_5",4973462,891156420,3968654623477717585023996569169645247500,39555920283099145146703048062954683053382001446237311602567521740784680687510314355453383893420559346141693468475392⟩,
  ⟨"x215_5",4807963,861501960,3835589496476859401281070057448922815000,671065418032343474084128444667990805874640478894361247847066927356488572986155060991386539921803072464662961542135808⟩,
  ⟨"x242_5",4746810,560621820,57547238719729036506877590626436958612500,641667827471752280609341086630854398255380597728790809213579825008985992442858871246404442812768907046235863380918272⟩,
  ⟨"x251_5",4702186,519968680,2315387356476832788292585900345402115000,224638806588837848011807628943956416855504068265280534107333328896⟩,
  ⟨"x217_5",4668843,836573980,3725045286994235064819487874532004152500,669834105338706146608744724664861317943231737042159202638693543187605894180795773160428881208654772304454066458591232⟩,
  ⟨"x33_5",4634919,0,56067989216196050320692137135972781720000,1108147571125960430930034454507865856504196220678401295179149979811346657260238586628699848704⟩,
  ⟨"x223_5",4541053,519968680,139001380110092553266125051272469935515000,4338723666714348604864887840656902732903311301857373909077097576758193365004476887330598242222080⟩,
  ⟨"x32_5",4442686,0,53742785653011092633289539959438705680000,73333295148041499105664044782737613797948643143277823076548452865973963928570126684534079488⟩,
  ⟨"x168_5",4407490,243269620,41985665289531931699998330031281674637500,126506475994556609631358287715273060826817872934233275939174292291146129560567808⟩,
  ⟨"x218_5",4359183,458508600,2042548137324346239004457781256168350000,15541351137805832570950327390990909492021722854113427765651524143699529107981188726784⟩,
  ⟨"x238_5",4323311,519968680,120844418050427725562835510247583516555000,75093294231594495084199981857523316645569071684524044065619989798162267919651885548227998515200⟩,
  ⟨"x245_5",4284320,477751780,57178109066609293757716104756814216287500,680915919581442093887197161730606826069034244267731000230481445392121379363686170879192390643754105212103746501214208⟩,
  ⟨"x244_5",4145200,452823800,57067564857126669421254522573897297625000,680915919581442093887197161730606826069034244267784920123815746671710713393860210141188702039916039810632265762865152⟩,
  ⟨"x198_5",4135125,560621820,36735290978603974451629313161628426812500,11235728329440613212876445028556577374104769401343662526407130541054444098903501463816747553817560134177710038581248⟩]
def items5_210 : Items := [
  ⟨"x132_5",3986463,391367240,1742971104024255193225242956168333815000,146783911423364576743092537299333566102058658327384469676328791984668038041267519916504996560143386773815296⟩,
  ⟨"x219_5",3941962,383750180,1708515981827012086028957629809026807500,39402006196394479212280083062563497061955908714712056801704061963917161852287394434595301645597659700257230736588800⟩,
  ⟨"x59_5",3898726,698582500,3110880567996109320229734067375588567500,2575176942011508134380815474925883676455922216074071399524659242778244119521582398610018191969118634593088438272⟩,
  ⟨"x201_5",3894569,0,803461698005796829865779934985720000,75167773359479224731729171903005784418021671407178381237477188356395480004234693394641438375936⟩,
  ⟨"x258_5",3788753,0,29494557309692272793270972694242193480000,9293976642026092768599783453367787866789347143314550707010694741186055893771124055834886144⟩,
  ⟨"x225_5",3729912,608785980,24422867406684662348971138648500321435000,3370020651340582377168061099233023633968885934990832385670168707072⟩,
  ⟨"x231_5",3722324,0,29494415527129306278374519135863818960000,75167773359479224731729171903005784418021767199841698454178059098714000819112188623856760520704⟩,
  ⟨"x191_5",3714300,243269620,18400721330673737556049524994766887437500,126506475994556609631358287715273060826817872934233275938569829381338814973214720⟩,
  ⟨"x61_5",3706904,664211460,2958403111877818094028493920707735707500,151627780500335607775614591030211571830052932505442050673138429443344677591201125374679792768099511252056801280⟩,
  ⟨"x58_5",3694618,662009920,2948058813279057745837307928484348840000,19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768313445613763035136⟩,
  ⟨"x293_5",3675531,452823800,2016529305167222978790530244722977345000,669834105338706146608743681702441434686355567597966723873038626266139999981681986997552512626713191937518163179077632⟩,
  ⟨"x239_5",3657068,519968680,65287867770946082539143630371642665715000,8343699359066055009355553539724813064234555360878645004774939553717282518987225669872983736320⟩,
  ⟨"x151_5",3615952,0,714083065062813469020634631873760000,1145832736688148423526000699730275222487692962722096983544465805570214474102123910041436160⟩,
  ⟨"x133_5",3610622,0,62972811254036769391817750582075569200000,75167773359479224731729171903005784418413319798840919958841393418522045122635563381747248791552⟩,
  ⟨"x57_5",3573015,640220900,2850871614091836848836654679694744887500,21644168442843647028229453180496197267350722638468941405144273320301440085219266296542053671776983839940318068736⟩,
  ⟨"x179_5",3549523,0,572300502096298572567076253499240000,75167773359479224731729171903005784418015541437072306190023704043467201266157098014046966251520⟩,
  ⟨"x259_5",3443707,0,29494326148496363295013673990560707000000,9293976642026092768599783453367787866789347508689960039736424292029892820386542702636826624⟩,
  ⟨"x74_5",3397580,608785980,2711829949506838113571505963332483275000,3370020651340582377168061099233023633968885930268465902800523493376⟩,
  ⟨"x130_5",3335483,0,118529361533518412415509630458016420040000,75167773359479224731729171903005784418456133893013860728821779738593675855324980643521026326528⟩,
  ⟨"x299_5",3324533,0,113111816995669492301577464578463372040000,20887575929211038972251491008864116231077847299057860495632546686994650462199496778448896⟩,
  ⟨"x278_5",3296523,267742200,1192801987992899403042968325109712865000,69992023193056381579920071269654962190322036266339921071888564379090099835230633316769576809018687488⟩,
  ⟨"x290_5",3290036,383750180,1708515981827012086028957629809026807500,39402006196394479212280083062563497061955908714712055951520848719674345836840403376502546915862452037903541950480384⟩,
  ⟨"x60_5",3264637,584965040,2604448122952995337748221187706409810000,21794475168141172354814379938205047614046334053869208400163660215818899753063566357878427905467112367129762988032⟩,
  ⟨"x266_5",3174878,0,52449663657249374229048366850207658640000,16908990037932745835008433023689549510274198092679078756108834867023115940606452365787136⟩,
  ⟨"x69_5",3128779,560621820,2496203167769590064413598297262638332500,11235728329440613212876445028556577374104769401343662526407130541054444098903501463735617915402953452481921033437184⟩,
  ⟨"x170_5",3099063,0,11469485353272121654707497889855084360000,19042751622642097566568097514842791012106031357714030774631865342056653299338987753452715693661334011904⟩,
  ⟨"x129_5",3060568,0,255215023447566613252375389719362647840000,4347067366073414659874243394196627545737990285160869330210658998421012153256143218617612893159424⟩,
  ⟨"x189_5",3049824,0,40902599710043162357018415642203673120000,524682904356589010513056025820617082460129618016342263035515070922015337611264⟩,
  ⟨"x211_5",2959687,0,318167269129045489587585380925360000,4805970830822047685388798838881492257856085175302468732380843617599994692491524845873028258594816⟩,
  ⟨"x262_5",2948650,0,0,54144532137310207853883121429858119108706670658088761153606255640576⟩,
  ⟨"x194_5",2921881,0,472622130486155863159669156680120000,9293976642026092768599783453367787866789335451301452059787349111707392982915346090963238912⟩,
  ⟨"x10_5",2901898,519968680,2315387356476832788292585900345402115000,116567740820422970122169308273161117745136955831208338522112⟩,
  ⟨"x226_5",2891227,458508600,23753585594502170474404090466424006510000,15541351137805832570726537051269349974338117754279326138073274058631890202216257028096⟩,
  ⟨"x280_5",2855452,0,330839567519640966706110778305600000,75167773359479224731729171903005784418021000940379252411101656579570947001609523476330797072384⟩,
  ⟨"x176_5",2847371,0,29494557309692272793270972694242193480000,1145832736688148423526000699730275222583473568650805704466132943768530547143824641424883712⟩]
def items5_245 : Items := [
  ⟨"x68_5",2831788,507406240,2260138641650705498995038939360618440000,153914086704665934424007962811069248302262175717721252665131372927891810030236682860906420783623030119864836554752⟩,
  ⟨"x3_5",2797164,0,61169569426593936973064863729615354320000,87112285931760246647214195312891367784448⟩,
  ⟨"x192_5",2735280,243269620,41985428463005131643266017947858397837500,126448579949937951533646502222768716872891237941900455656852332044238515702071296⟩,
  ⟨"x112_5",2688964,0,34576003728630132088855381144513266240000,19042785798434672301129415835190090156299011675396625195748425887036469233004345162936402068816120512512⟩,
  ⟨"x118_5",2669240,0,62972811254036769391817750582075569200000,75167773359479224731729171903005784418407094035706152285354312633724246991429538301473701494784⟩,
  ⟨"x70_5",2666289,477751780,2127073514649847315252112427639896007500,671065418032343474084127401705570922617764309450114638563494372041059948920811868226298259260825572961054195001065472⟩,
  ⟨"x202_5",2645731,0,33590176508103241449554831060092708200000,19042785798434672301129415835190089724939865000986388481076184494722378454824889682758666934457146015744⟩,
  ⟨"x241_5",2624377,0,89290123362793830829679707193540108760000,641513913385047614674918121630463212263954504997265553562533151987875657592188960267210216919966942799426595474898944⟩,
  ⟨"x229_5",2596093,0,173401734777006712467340201244760000,19042751622642097566568097514842791012106031357714030774631865342056653299319180712824149609262948024320⟩,
  ⟨"x73_5",2558895,458508600,2042548137324346239004457781256168350000,15541351137805832570726537051269349974338117754279326138073274053909523719346611814400⟩,
  ⟨"x71_5",2527169,452823800,2016529305167222978790530244722977345000,669834105338706146608743681702441434686355567597966513248455289151766604145626619656687874836522353945807507138019328⟩,
  ⟨"x175_5",2502325,0,29494326148496363295013673990560707000000,127314748520905380391777855525586142057739737193246911873792269935176823877574935135125504⟩,
  ⟨"x312_5",2413612,0,82119413310801163389784704413454382560000,20887575929211038972251491008864116231077847299057860495612264287062405348692582924812288⟩,
  ⟨"x76_5",2413001,0,202678448661618993438495090395880000,4271974071841820164790043412339104230828039843310762517345634786735918078658567610970373424676864⟩,
  ⟨"x95_5",2365400,0,23585180785384994200681117119938064000000,61514547407324228818772085785865451047049679353621550552656206215175731150848⟩,
  ⟨"x205_5",2356634,0,17317655751184968213069610605688885920000,524682904356589010513056025820617082460129618016342262431052161114700750258176⟩,
  ⟨"x306_5",2263957,0,21457259972381045317255606685198669160000,994646472819573286036201082991282627059601267163951797993705206509766922698470495092736⟩,
  ⟨"x56_5",2184185,391367240,1742573168311410174033171407135247175000,146783911423364576743092537299333564321408100855419012518161779517195471308881405096507486396349179871887360⟩,
  ⟨"x107_5",2176583,0,181501511108420142525393968818535378040000,75093294231594495084199981857523316529442689579870449934657885468821058189416769274345986981888⟩,
  ⟨"x281_5",2172235,0,73906923629630419546303973535406327800000,16908990037932745835008433023689549510274198092679078756108834876685077764557746473009152⟩,
  ⟨"x277_5",2142761,0,22120864556565896801559800510438868600000,19042785798434672301129415835190089724939865000986388481076184494722378454805082642130100850058760028160⟩,
  ⟨"x67_5",2141674,383750180,1708515981827012086028957629809026807500,39402006196394479212280083062563497061955908714712055951520848719674345836840403376502546915862415144415394531377152⟩,
  ⟨"x37_5",2113565,0,0,4805970830822047685388798838881492257856085175302468732380843617599994383006515024527959533813760⟩,
  ⟨"x162_5",2042090,243269620,18400484504146937499317212911343610637500,126448579949937951533646502222768716872891237941900455656247869134431201114718208⟩,
  ⟨"x110_5",2019268,0,46045315680167476736850411694167105840000,4955489923336511391156450358313792265024948902104149098518528844238327992784167825203617396632322048⟩,
  ⟨"x35_5",1980499,0,472622130486155863159669156680120000,1145832736688148423526000699730275222487680905333589003595390625092973312311875481416761344⟩,
  ⟨"x77_5",1914070,0,330839567519640966706110778305600000,75167773359479224731729171903005784418014775177244484737614575794773148870403498396057249775616⟩,
  ⟨"x264_5",1808254,0,29494084687561786637407813025085513360000,9166661893505187388208005597842201731723630368710429691345935962946664557625242977336033280⟩,
  ⟨"x17_5",1802278,0,397935712845019192071549033086640000,1891078499020614477757123106263904973971603858374723695046394594482716672⟩,
  ⟨"x11_5",1800288,0,0,224638803008928264549091255818857761432381812970722703251616038912⟩,
  ⟨"x30_5",1782955,0,60662153338420118072529097728255713400000,20887575929211038970526054422166475284219158333488604132499487034348402152984918471213056⟩,
  ⟨"x289_5",1675636,0,11469311951537344647995030549653839600000,19042751622642097566568097514842791012106031357714030774631865342056653299299373672195583524864562036736⟩,
  ⟨"x21_5",1672210,0,236826526800056732312083423276800000,61514547407324228818772085785865451047049679353621549948193296407861143797760⟩,
  ⟨"x75_5",1639155,0,136685992753615720477832465372124533400000,4338723666714348604864887840656902732789931151761951987780313630301504890361266908873531796226048⟩,
  ⟨"x34_5",1635453,0,241460934576657605860965475193640000,127314748520905380391777855525586135831976602425573424793007472137044584834826533852938240⟩]
def items5_280 : Items := [
  ⟨"x15_5",1633300,0,0,1725436586697640946858688965569256363112777243052041371756370346377216⟩,
  ⟨"x65_5",1618031,0,55051035551959446442463992329174320280000,641513913385047614674918121630463212263954504997265553562533151987875657592188960267129087281552336117730806469754880⟩,
  ⟨"x137_5",1564370,0,39286059760990136644486499458945215600000,466447625101493463009990540196130488178455748775163631617695214884221878272⟩,
  ⟨"x64_5",1541578,0,52449663657249374229048366850207658640000,16908990037932745835008433023689549510274198092679078756108834867013671207640713075359744⟩,
  ⟨"x265_5",1516298,0,34576003728630132088855381144513266240000,4955489923336511391156450358313792265024948902104149098518528844238327972977127196637532998246334464⟩,
  ⟨"x84_5",1497839,0,50961473211260905377927793206713203320000,20657999024695268717247353376024094994637646342633788102645274852325180976134729557377528269911777672192656471155015680000⟩,
  ⟨"x40_5",1494245,267742200,1192404052280054383850896776076626225000,69992023193056381579920071269530730756079806118166095466367577920945979873731528579844788415828590592⟩,
  ⟨"x273_5",1473065,0,33590176508103241449554831060092708200000,4955489923336511391156450358313360905878274491867434426277136530147549793521647018902398639271837696⟩,
  ⟨"x48_5",1423427,0,173401734777006712467340201244760000,17917957937422433684459538244547554224973163977877196279199912807710334969480901644304152114969628901376⟩,
  ⟨"x39_5",1421413,0,118529030693950892774542924347238114440000,75093294231594495084199981857523316529442689579870449934657885468820439219397126584208537419776⟩,
  ⟨"x184_5",1377614,0,40902362883516362300286103558780396320000,466786859737930912801270533316273128533494625683521980713554824014401479114752⟩,
  ⟨"x23_5",1357666,243269620,1083065579488769342979914389078001517500,126444961447149285402539515629487195375770823254879495932296607556255766741516288⟩,
  ⟨"x18_5",1255809,0,31774914877057075576823538818158324920000,466447625101493463009990540196130488178455748775163480501967763055575040000⟩,
  ⟨"x47_5",1172666,0,0,19042751622642097566568097514842791012106031357714030774631865342056653299279566631567017440466176049152⟩,
  ⟨"x13_5",1148362,0,0,54130517917638393962729866229406602211912079035919136672863261556736⟩,
  ⟨"x66_5",1006346,0,34239087810834384387215714864365788480000,9850501549098619803069760025035903451269934817616361666987073351061430442874302652934696202135835591897446002720768⟩,
  ⟨"x43_5",970095,0,22120864556565896801559800510438868600000,4955489923336511391156450358313360905878274491867434426277136530147549773714606390336314240885850112⟩,
  ⟨"x78_5",941382,0,0,9166661893505187388208005597842201730957370906264386614943416819892847054960095451372584960⟩,
  ⟨"x9_5",866872,0,29494084687561786637407813025085513360000,6992022597213716563483303940851948561116275209834332160⟩,
  ⟨"x36_5",846122,0,318167269129045489587585380925360000,533996758980227520598755426542388028650676130589163192486760401955555240930169958850809246515200⟩,
  ⟨"x38_5",755170,0,62972480414469249750851044471297263600000,8343699359066055009355553539724812948059133398917342430345368119506643924856667053943647371264⟩,
  ⟨"x22_5",693190,0,23584943958858194143948805036514787200000,3618502788666131106986593281521497120414687020801268230695959307561872654336⟩,
  ⟨"x54_5",684424,0,17317418924658168156337298522265609120000,466786859737930912801270533316273128533494625683521980109091914207086891761664⟩,
  ⟨"x31_5",630657,0,21457259972381045317255606685198669160000,994646472819573286036201082991282627059601267163951797993705206500322189732731204665344⟩,
  ⟨"x42_5",546203,0,12455139172064235287295580634074397640000,34175792574734561318320347299144192980317682594421116560544979815933714875011055101586150751469568⟩,
  ⟨"x44_5",502970,0,11469311951537344647995030549653839600000,4374501449566023848745004454235242730706338861786424872851541212819906018205792475013110752432095232⟩,
  ⟨"x12_5",332332,0,21711037457177824235399632685167838160000,3369993333393829974333376885877453834204643057539938043007596494848⟩,
  ⟨"x20_5",308561,0,7511144883933061067662960640786890680000,14134776518227074636666380005943348126619871175005102780700301438987796480⟩]
def items5 : Items := [items5_0, items5_35, items5_70, items5_105, items5_140, items5_175, items5_210, items5_245, items5_280].flatten
def stages : Stages := [
  (0,items1),
  (4038522402880376587302490589540458528,items2),
  (1809228146149717195127315303807965440,items3),
  (641058938601444741652942233949971200,items4),
  (126057790018027093746134833143576000,items5)]
theorem exhausted : search prices agePrice stages 0 0 budget ageCap = false := by
  native_decide
/- Order of the row bits, starting from bit zero. -/
def packNames : List String := [
  "Adj_176",
  "Adj_33",
  "AA_2",
  "AA_41",
  "AA_7",
  "AA_19",
  "AA_4",
  "AA_5",
  "AA_1",
  "AA_8",
  "AA_29",
  "AA_72",
  "AA_28",
  "AA_24",
  "AA_51",
  "AA_50",
  "AA_25",
  "Adj_162",
  "AA_49",
  "Adj_32",
  "AA_45",
  "AA_14",
  "Adj_155",
  "Adj_28",
  "Adj_316",
  "Adj_4",
  "AA_46",
  "Adj_320",
  "Adj_248",
  "AA_26",
  "Adj_296",
  "AA_81",
  "Adj_237",
  "Adj_156",
  "Adj_300",
  "Adj_304",
  "AA_87",
  "Adj_308",
  "Adj_238",
  "Adj_285",
  "Adj_287",
  "Adj_270",
  "AA_68",
  "Adj_18",
  "Adj_283",
  "AA_74",
  "AA_80",
  "Adj_279",
  "AA_61",
  "AA_73",
  "Adj_294",
  "Adj_106",
  "Adj_255",
  "Adj_168",
  "Adj_77",
  "AA_79",
  "Adj_121",
  "AA_6",
  "AA_58",
  "Adj_263",
  "AA_59",
  "AA_47",
  "AA_53",
  "Adj_145",
  "AA_11",
  "AA_13",
  "AA_37",
  "AA_78",
  "Adj_275",
  "AA_3",
  "AA_9",
  "AA_10",
  "AA_12",
  "AA_15",
  "AA_16",
  "AA_17",
  "AA_18",
  "AA_20",
  "AA_21",
  "AA_22",
  "AA_23",
  "AA_27",
  "AA_30",
  "AA_31",
  "AA_32",
  "AA_33",
  "AA_34",
  "AA_35",
  "AA_36",
  "AA_38",
  "AA_39",
  "AA_40",
  "AA_42",
  "AA_43",
  "AA_44",
  "AA_48",
  "AA_52",
  "AA_54",
  "AA_55",
  "AA_56",
  "AA_57",
  "AA_60",
  "AA_62",
  "AA_63",
  "AA_64",
  "AA_65",
  "AA_66",
  "AA_67",
  "AA_69",
  "AA_70",
  "AA_71",
  "AA_75",
  "AA_76",
  "AA_77",
  "AA_82",
  "AA_83",
  "AA_84",
  "AA_85",
  "AA_86",
  "AA_88",
  "AA_89",
  "AA_90",
  "Adj_1",
  "Adj_2",
  "Adj_3",
  "Adj_5",
  "Adj_6",
  "Adj_7",
  "Adj_8",
  "Adj_9",
  "Adj_10",
  "Adj_11",
  "Adj_12",
  "Adj_13",
  "Adj_14",
  "Adj_15",
  "Adj_16",
  "Adj_17",
  "Adj_19",
  "Adj_20",
  "Adj_21",
  "Adj_22",
  "Adj_23",
  "Adj_24",
  "Adj_25",
  "Adj_26",
  "Adj_27",
  "Adj_29",
  "Adj_30",
  "Adj_31",
  "Adj_34",
  "Adj_35",
  "Adj_36",
  "Adj_37",
  "Adj_38",
  "Adj_39",
  "Adj_40",
  "Adj_41",
  "Adj_42",
  "Adj_43",
  "Adj_44",
  "Adj_45",
  "Adj_46",
  "Adj_47",
  "Adj_48",
  "Adj_49",
  "Adj_50",
  "Adj_51",
  "Adj_52",
  "Adj_53",
  "Adj_54",
  "Adj_55",
  "Adj_56",
  "Adj_57",
  "Adj_58",
  "Adj_59",
  "Adj_60",
  "Adj_61",
  "Adj_62",
  "Adj_63",
  "Adj_64",
  "Adj_65",
  "Adj_66",
  "Adj_67",
  "Adj_68",
  "Adj_69",
  "Adj_70",
  "Adj_71",
  "Adj_72",
  "Adj_73",
  "Adj_74",
  "Adj_75",
  "Adj_76",
  "Adj_78",
  "Adj_79",
  "Adj_80",
  "Adj_81",
  "Adj_82",
  "Adj_83",
  "Adj_84",
  "Adj_85",
  "Adj_86",
  "Adj_87",
  "Adj_88",
  "Adj_89",
  "Adj_90",
  "Adj_91",
  "Adj_92",
  "Adj_93",
  "Adj_94",
  "Adj_95",
  "Adj_96",
  "Adj_97",
  "Adj_98",
  "Adj_99",
  "Adj_100",
  "Adj_101",
  "Adj_102",
  "Adj_103",
  "Adj_104",
  "Adj_105",
  "Adj_107",
  "Adj_108",
  "Adj_109",
  "Adj_110",
  "Adj_111",
  "Adj_112",
  "Adj_113",
  "Adj_114",
  "Adj_115",
  "Adj_116",
  "Adj_117",
  "Adj_118",
  "Adj_119",
  "Adj_120",
  "Adj_122",
  "Adj_123",
  "Adj_124",
  "Adj_125",
  "Adj_126",
  "Adj_127",
  "Adj_128",
  "Adj_129",
  "Adj_130",
  "Adj_131",
  "Adj_132",
  "Adj_133",
  "Adj_134",
  "Adj_135",
  "Adj_136",
  "Adj_137",
  "Adj_138",
  "Adj_139",
  "Adj_140",
  "Adj_141",
  "Adj_142",
  "Adj_143",
  "Adj_144",
  "Adj_146",
  "Adj_147",
  "Adj_148",
  "Adj_149",
  "Adj_150",
  "Adj_151",
  "Adj_152",
  "Adj_153",
  "Adj_154",
  "Adj_157",
  "Adj_158",
  "Adj_159",
  "Adj_160",
  "Adj_161",
  "Adj_163",
  "Adj_164",
  "Adj_165",
  "Adj_166",
  "Adj_167",
  "Adj_169",
  "Adj_170",
  "Adj_171",
  "Adj_172",
  "Adj_173",
  "Adj_174",
  "Adj_175",
  "Adj_177",
  "Adj_178",
  "Adj_179",
  "Adj_180",
  "Adj_181",
  "Adj_182",
  "Adj_183",
  "Adj_184",
  "Adj_185",
  "Adj_186",
  "Adj_187",
  "Adj_188",
  "Adj_189",
  "Adj_190",
  "Adj_191",
  "Adj_192",
  "Adj_193",
  "Adj_194",
  "Adj_195",
  "Adj_196",
  "Adj_197",
  "Adj_198",
  "Adj_199",
  "Adj_200",
  "Adj_201",
  "Adj_202",
  "Adj_203",
  "Adj_204",
  "Adj_205",
  "Adj_206",
  "Adj_207",
  "Adj_208",
  "Adj_209",
  "Adj_210",
  "Adj_211",
  "Adj_212",
  "Adj_213",
  "Adj_214",
  "Adj_215",
  "Adj_216",
  "Adj_217",
  "Adj_218",
  "Adj_219",
  "Adj_220",
  "Adj_221",
  "Adj_222",
  "Adj_223",
  "Adj_224",
  "Adj_225",
  "Adj_226",
  "Adj_227",
  "Adj_228",
  "Adj_229",
  "Adj_230",
  "Adj_231",
  "Adj_232",
  "Adj_233",
  "Adj_234",
  "Adj_235",
  "Adj_236",
  "Adj_239",
  "Adj_240",
  "Adj_241",
  "Adj_242",
  "Adj_243",
  "Adj_244",
  "Adj_245",
  "Adj_246",
  "Adj_247",
  "Adj_249",
  "Adj_250",
  "Adj_251",
  "Adj_252",
  "Adj_253",
  "Adj_254",
  "Adj_256",
  "Adj_257",
  "Adj_258",
  "Adj_259",
  "Adj_260",
  "Adj_261",
  "Adj_262",
  "Adj_264",
  "Adj_265",
  "Adj_266",
  "Adj_267",
  "Adj_268",
  "Adj_269",
  "Adj_271",
  "Adj_272",
  "Adj_273",
  "Adj_274",
  "Adj_276",
  "Adj_277",
  "Adj_278",
  "Adj_280",
  "Adj_281",
  "Adj_282",
  "Adj_284",
  "Adj_286",
  "Adj_288",
  "Adj_289",
  "Adj_290",
  "Adj_291",
  "Adj_292",
  "Adj_293",
  "Adj_295",
  "Adj_297",
  "Adj_298",
  "Adj_299",
  "Adj_301",
  "Adj_302",
  "Adj_303",
  "Adj_305",
  "Adj_306",
  "Adj_307",
  "Adj_309",
  "Adj_310",
  "Adj_311",
  "Adj_312",
  "Adj_313",
  "Adj_314",
  "Adj_315",
  "Adj_317",
  "Adj_318",
  "Adj_319",
  "Adj_321",
  "Adj_322",
  "Adj_323",
  "Adj_324"]
def flowWeights : List (String → ℚ) := [fun _ => 0,
  fun n => if n = "Flct_5" then 50000 else if n = "Sawti_H1" then -60000 else if n = "Sawti_H2" then 50000 else 0,
  fun n => if n = "Flct_6" then 50000 else if n = "Sawti_H2" then -60000 else if n = "Sawti_H3" then 50000 else 0,
  fun n => if n = "Flct_7" then 50000 else if n = "Sawti_H3" then -60000 else if n = "Sawti_H4" then 50000 else 0,
  fun n => if n = "Flct_8" then 50000 else if n = "Sawti_H4" then -60000 else if n = "Sawti_H5" then 50000 else 0]
def ageBase (n : String) : ℚ := ([
  ("AA_8", 514860980),
  ("AA_10", 354524100),
  ("AA_23", 165865650),
  ("AA_28", 241567280),
  ("AA_29", 513254650),
  ("AA_40", 182551500),
  ("AA_56", 266841300),
  ("AA_57", 436514250),
  ("AA_58", 451370400),
  ("AA_59", 476306250),
  ("AA_60", 398839800),
  ("AA_61", 452871450),
  ("AA_62", 116829900),
  ("AA_63", 46834025),
  ("AA_67", 261647850),
  ("AA_68", 345958800),
  ("AA_69", 382242150),
  ("AA_70", 325739850),
  ("AA_71", 308743500),
  ("AA_72", 334444740),
  ("AA_73", 312619500),
  ("AA_74", 415081350),
  ("AA_79", 263518650),
  ("AA_80", 446872950)] : List (String × ℚ)).lookup n |>.getD 0
def base (n : String) : ℚ := ([
  ("AA_1", 46812666),
  ("AA_2", 133914936),
  ("AA_3", 258802092),
  ("AA_4", 61063634),
  ("AA_5", 54291103),
  ("AA_6", 172094192),
  ("AA_7", 82767028),
  ("AA_8", 355848191),
  ("AA_9", 79028046),
  ("AA_10", 261757861),
  ("AA_11", 162163126),
  ("AA_12", 29136371),
  ("AA_13", 103440097),
  ("AA_14", 72737419),
  ("AA_15", 147121471),
  ("AA_16", 119927977),
  ("AA_17", 162342311),
  ("AA_18", 115721874),
  ("AA_19", 70082008),
  ("AA_20", 26946137),
  ("AA_21", 150626302),
  ("AA_22", 63194374),
  ("AA_23", 122464613),
  ("AA_24", 346615941),
  ("AA_25", 120900049),
  ("AA_26", 172819100),
  ("AA_27", 104926294),
  ("AA_28", 166960118),
  ("AA_29", 354737880),
  ("AA_30", 162542446),
  ("AA_31", 57493594),
  ("AA_32", 415900585),
  ("AA_33", 433896453),
  ("AA_34", 147315368),
  ("AA_35", 178395775),
  ("AA_36", 76215414),
  ("AA_37", 190381928),
  ("AA_38", 70031009),
  ("AA_39", 131815390),
  ("AA_40", 134784307),
  ("AA_41", 91839533),
  ("AA_42", 47812585),
  ("AA_43", 84918566),
  ("AA_44", 44028122),
  ("AA_45", 171062462),
  ("AA_46", 80186569),
  ("AA_47", 105629317),
  ("AA_48", 128216886),
  ("AA_49", 97492043),
  ("AA_50", 156761201),
  ("AA_51", 293980684),
  ("AA_52", 121396601),
  ("AA_53", 70730698),
  ("AA_54", 63069190),
  ("AA_55", 208657695),
  ("AA_56", 197018523),
  ("AA_57", 322294143),
  ("AA_58", 333263013),
  ("AA_59", 351674022),
  ("AA_60", 294477797),
  ("AA_61", 334371260),
  ("AA_62", 144291571),
  ("AA_63", 57842689),
  ("AA_64", 140537405),
  ("AA_65", 147507189),
  ("AA_66", 91743205),
  ("AA_67", 193183954),
  ("AA_68", 255433833),
  ("AA_69", 282223069),
  ("AA_70", 240505425),
  ("AA_71", 227956420),
  ("AA_72", 231152808),
  ("AA_73", 230818189),
  ("AA_74", 306469509),
  ("AA_75", 152007824),
  ("AA_76", 217353955),
  ("AA_77", 172412122),
  ("AA_78", 84796123),
  ("AA_79", 194565292),
  ("AA_80", 329942347),
  ("AA_81", 48588410),
  ("AA_82", 222464557),
  ("AA_83", 160346079),
  ("AA_84", 136549962),
  ("AA_85", 124442492),
  ("AA_86", 99137822),
  ("AA_87", 196317282),
  ("AA_88", 127064461),
  ("AA_89", 145312334),
  ("AA_90", 196843473)] : List (String × ℚ)).lookup n |>.getD 0

/- Original row multipliers used to certify the capacity and the master inequality. -/
def ageWeights (n : String) : ℚ :=
  if n = "_EAge_31" then -200000 else ageBase n
def mainWeights (n : String) : ℚ :=
  scale * base n

theorem domains_ok : (allItems stages).all (fun z => binaryNames.contains z.name) = true := by
  native_decide
theorem packs_ok : packChecks packNames (allItems stages) = true := by native_decide
theorem flows_ok : flowChecks flowWeights [] stages = true := by native_decide
theorem age_ok : check (ageSlack ageCap (allItems stages)) ageWeights = true := by native_decide
theorem loss_ok : check (master stages prices scale agePrice ageCap budget) mainWeights = true := by
  native_decide


/- Additional checks for the activity tables in proof.md. -/
private def activityOK (r : Row) : Bool :=
  let b := qlinear originalQ r.coefficients
  if r.name.startsWith "AA_" then b == 1
  else if r.name.startsWith "Adj_" then b == 0 || b == 1
  else if r.name.startsWith "Sawti_H" then b == 0
  else if r.name.startsWith "Flct_" then decide (b < 0)
  else r.name.startsWith "_EAge_" && decide (0 < b)

theorem supplied_details :
    model.variables.length = 1919 ∧ model.rows.length = 435 ∧
    (model.variables.filter (fun v => v.name.startsWith "x")).length = 1914 ∧
    (Source.nonzero.filter (fun t => t.1.startsWith "x")).length = 78 ∧
    model.rows.all activityOK = true ∧
    10000 * qobjective originalQ = -26079583300 := by
  native_decide

theorem gap_arithmetic :
    dual = candidateValue ∧ 0 < candidateValue * dual ∧
    |candidateValue - dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| ≤ 1/10000 := by
  native_decide

end MilpProof

open MilpProof in
theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  exact bound stages prices scale agePrice ageCap budget packNames flowWeights
    ageWeights mainWeights (by native_decide) domains_ok packs_ok flows_ok age_ok loss_ok exhausted
