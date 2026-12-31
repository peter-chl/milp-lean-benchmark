import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Portable MilpGoal.Statement
set_option maxHeartbeats 2000000

namespace German
deriving instance DecidableEq for Domain, Sense, Variable, Row

abbrev Key := Nat × Nat
abbrev State := Key → ℤ
abbrev Poly := List (Key × ℤ)

def ev (w : State) (p : Poly) : ℤ := (p.map fun t => t.2 * w t.1).sum
def times (a : ℤ) (p : Poly) : Poly := p.map fun t => (t.1,a*t.2)

@[simp] theorem ev_nil (w : State) : ev w [] = 0 := rfl
@[simp] theorem ev_cons (w : State) (t : Key × ℤ) (p : Poly) :
    ev w (t :: p) = t.2 * w t.1 + ev w p := by simp [ev]
@[simp] theorem ev_app (w : State) (p q : Poly) :
    ev w (p ++ q) = ev w p + ev w q := by
  induction p <;> simp_all [add_assoc]
@[simp] theorem ev_times (w : State) (a : ℤ) (p : Poly) :
    ev w (times a p) = a * ev w p := by
  induction p with
  | nil => simp [times]
  | cons t p ih =>
    change ev w ((t.1, a*t.2) :: times a p) = _
    rw [ev_cons, ih, ev_cons, mul_add, mul_assoc]

def padded (i : Nat) := String.mk (List.replicate (7 - (toString i).length) '0') ++ toString i
def C (i : Nat) := "C" ++ padded i
def R (i : Nat) := "R" ++ padded i
def J := (List.range 5287).map (· + 240)
def I := (List.range 119).map (· + 1)
def K := (List.range 5253).map (· + 240)

def width (j : Nat) : Nat :=
  if [337,343,937,939,1126,1493,1495,1584,1932,1934,2339,2346,2733,
      2737,3024,3093,3306,3431,3686,4081,4137,4243,4775,4780,4854,5087,
      5089,5091,5221,5223,5247,5405,5407,5435,5500].contains j then 0
  else if j = 931 then 1
  else if j = 1844 ∨ j = 2182 then 2
  else if [3297,5121,5123,5314].contains j then 5 else 6

def binary (j : Nat) : Variable := ⟨C j,.integer,some (0,1),some (1,1)⟩
def second (j : Nat) : Variable :=
  ⟨C (j+5287),.integer,some (0,1),some (width j,1)⟩
def link (j : Nat) : Row :=
  ⟨R (j+5253),.le,(0,1),none,
   (if width j = 0 then [] else [(C j, (-(width j : ℤ),1))]) ++ [(C (j+5287),(1,1))]⟩

theorem namedPairs : ∀ j ∈ J,
    model.variables.toArray[j-1]? = some (binary j) ∧
    model.variables.toArray[j+5286]? = some (second j) ∧
    model.rows.toArray[j+5252]? = some (link j) := by native_decide

theorem fromIndex {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs.toArray[i]? = some a) : a ∈ xs := by
  rw [List.getElem?_toArray] at h
  exact List.mem_of_getElem? h

noncomputable def state (x : Val) : State := fun p =>
  if x (C p.1) = 1 ∧ x (C (p.1+5287)) = p.2 then 1 else 0

theorem nonneg (x : Val) (t : Key) : 0 ≤ state x t := by
  unfold state
  split <;> decide

def basis (j : Nat) (z : Bool) (n : Nat) : Poly :=
  (List.range n).map (fun k => ((j,k), if z then (k : ℤ) else 1))

theorem evalBasis (x : Val) (j k n : Nat) (z : Bool) (hk : x (C (j+5287)) = k) :
    ev (state x) (basis j z n) =
      if x (C j) = 1 ∧ k < n then (if z then (k : ℤ) else 1) else 0 := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    rw [basis, List.range_succ, List.map_append, ev_app]
    unfold basis at ih
    rw [ih,List.map_cons,List.map_nil,ev_cons,ev_nil]
    simp only [state, hk, Nat.cast_inj, add_zero]
    by_cases hy : x (C j) = 1
    · rcases lt_trichotomy k n with h|h|h
      · simp [hy,h,h.ne,Nat.lt_succ_of_lt h]
      · subst k
        simp [hy]
      · simp [hy,not_lt.mpr h.le, h.ne', not_lt.mpr (show n+1 ≤ k from h)]
    · simp [hy]

theorem pairValues (x : Val) (hx : Feasible x) (j : Nat) (hj : j ∈ J) :
    (ev (state x) (basis j false (width j+1)) : ℝ) = x (C j) ∧
    (ev (state x) (basis j true (width j+1)) : ℝ) = x (C (j+5287)) := by
  obtain ⟨hy,hz,hr⟩ := namedPairs j hj
  obtain ⟨⟨a,ha⟩,hl,hu⟩ := hx.1 _ (fromIndex hy)
  obtain ⟨⟨b,hb⟩,hlo,hup⟩ := hx.1 _ (fromIndex hz)
  have ya := hl (0,1) rfl
  have yb := hu (1,1) rfl
  have za := hlo (0,1) rfl
  have zb := hup (width j,1) rfl
  have zr := hx.2 _ (fromIndex hr)
  norm_num [binary, second, scalar] at ha hb ya yb za zb
  have linkBound : x (C (j+5287)) ≤ (width j : ℝ) * x (C j) := by
    by_cases hw : width j = 0
    · simpa [link,hw,rowOK,linear,scalar] using zr
    · simp [link,hw,rowOK,linear,scalar] at zr
      linarith
  rw [ha] at ya yb
  rw [hb] at za zb
  have ha0 : (0:ℤ) ≤ a := by exact_mod_cast ya
  have ha1 : a ≤ 1 := by exact_mod_cast yb
  have hb0 : (0:ℤ) ≤ b := by exact_mod_cast za
  have hb1 : b ≤ (width j : ℤ) := by exact_mod_cast zb
  have hk : x (C (j+5287)) = (b.toNat : ℝ) := by rw [hb]; exact_mod_cast (Int.toNat_of_nonneg hb0).symm
  have kn : b.toNat < width j + 1 := by omega
  rw [evalBasis x j _ _ _ hk, evalBasis x j _ _ _ hk]
  rcases (show a = 0 ∨ a = 1 by omega) with h | h
  · have z0 : x (C (j+5287)) = 0 := le_antisymm (by simpa [ha,h] using linkBound) (by rwa [hb])
    simp [ha,h,z0]
  · simp only [ha,h,Int.cast_one,kn,and_self,ite_true,Bool.false_eq_true,ite_false,Int.cast_natCast,hk]

/- Every substitution has an original column name and an independently checked
   integer scale. In particular the cost row uses 5000. -/
def decode (s : String) : Nat × Bool :=
  let i := ((s.drop 1).toNat?).getD 0
  if i ≤ 5526 then (i,false) else (i-5287,true)
def word (p : Nat × Bool) := C (if p.2 then p.1+5287 else p.1)
def rep (s : String) : Poly :=
  let p := decode s
  basis p.1 p.2 (width p.1+1)
def good (s : String) : Bool :=
  let p := decode s
  240 ≤ p.1 && p.1 ≤ 5526 && word p == s

theorem substCol (x : Val) (hx : Feasible x) (s : String) (h : good s) :
    (ev (state x) (rep s) : ℝ) = x s := by
  unfold good at h
  unfold rep
  obtain ⟨j,b,he⟩ : ∃ j b, decode s = (j,b) := ⟨_,_,rfl⟩
  rw [he] at h ⊢
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨l,u⟩,e⟩ := h
  have mem : j ∈ J := by
    simp only [J,List.mem_map,List.mem_range]
    exact ⟨j-240, by omega, by omega⟩
  rw [← e]
  cases b
  · exact (pairValues x hx j mem).1
  · exact (pairValues x hx j mem).2

def coef (a : ℤ) (q : Scalar) : ℤ := a*q.1 / q.2
def suitable (a : ℤ) (ts : Terms) : Bool :=
  ts.all fun t => good t.1 && decide ((coef a t.2 : ℚ) = a * qscalar t.2)
def encode (a : ℤ) (ts : Terms) : Poly :=
  ts.flatMap (fun t => times (coef a t.2) (rep t.1))

theorem enc (x : Val) (hx : Feasible x) (a : ℤ) (ts : Terms) (h : suitable a ts) :
    (ev (state x) (encode a ts) : ℝ) = a * linear x ts := by
  induction ts with
  | nil => simp [encode,linear]
  | cons t ts ih =>
    change (_ && suitable a ts) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hh : (coef a t.2 : ℝ) = a * scalar t.2 := by
      rw [castScalar]
      exact_mod_cast h.1.2
    change (ev (state x) (times (coef a t.2) (rep t.1) ++ encode a ts) : ℝ) =
      a * (scalar t.2 * x t.1 + linear x ts)
    rw [ev_app,ev_times,Int.cast_add,Int.cast_mul,ih h.2,substCol x hx _ h.1.1,hh,mul_add,mul_assoc]

def vs := model.variables.toArray
def rs := model.rows.toArray
def coeffs (i : Nat) : Terms := ((rs[i-1]?).map Row.coefficients).getD []
def tailAt (i : Nat) := (coeffs i).drop 1
def top (i : Nat) := (((vs[i-1]?).bind Variable.upper).getD (0,1)).1
def bottom (i : Nat) := (((vs[i+118]?).bind Variable.lower).getD (0,1)).1
def countRow (i : Nat) : Row :=
  ⟨R (i+1),.eq,(0,1),none,(C i,(1,1)) :: tailAt (i+1)⟩
def demandRow (i : Nat) : Row :=
  ⟨R (i+120),.eq,(0,1),none,(C (i+119),(-1,1)) :: tailAt (i+120)⟩
def groupRow (i : Nat) : Row := ⟨R i,.le,(1,1),none,coeffs i⟩
def costRow : Row := ⟨R 1,.eq,(0,1),none,(C 239,(1,1)) :: tailAt 1⟩

theorem paired :
    ∀ i ∈ I,
    vs[i-1]? = some ⟨C i,.continuous,some (1,1),some (top i,1)⟩ ∧
    vs[i+118]? = some ⟨C (i+119),.continuous,some (bottom i,1),none⟩ ∧
    rs[i]? = some (countRow i) ∧ rs[i+119]? = some (demandRow i) ∧
    suitable 1 (tailAt (i+1)) = true ∧ suitable 1 (tailAt (i+120)) = true := by
  native_decide

theorem groups :
    ∀ i ∈ K, rs[i-1]? = some (groupRow i) ∧ suitable (-1) (coeffs i) = true := by
  native_decide

theorem costs :
    rs[0]? = some costRow ∧ suitable (-5000) (tailAt 1) = true ∧
    model.offset = (0,1) ∧ model.objective = [("C0000239",(1,1))] := by
  native_decide

structure Cut where
  b : ℤ
  p : Poly
def Holds (w : State) (c : Cut) := c.b ≤ ev w c.p
def upper (i : Nat) : Cut := ⟨-top i,encode 1 (tailAt (i+1))⟩
def demand (i : Nat) : Cut := ⟨bottom i,encode 1 (tailAt (i+120))⟩
def group (i : Nat) : Cut := ⟨-1,encode (-1) (coeffs i)⟩
def objectivePoly := encode (-5000) (tailAt 1)

theorem pairRows (x : Val) (hx : Feasible x) (i : Nat) (hi : i ∈ I) :
    Holds (state x) (upper i) ∧ Holds (state x) (demand i) := by
  obtain ⟨a,b,c,d,h,k⟩ := paired i hi
  have n := (hx.1 _ (fromIndex (xs:=model.variables) a)).2.2 (top i,1) rfl
  have m := (hx.1 _ (fromIndex (xs:=model.variables) b)).2.1 (bottom i,1) rfl
  have u := hx.2 _ (fromIndex (xs:=model.rows) c)
  have v := hx.2 _ (fromIndex (xs:=model.rows) d)
  norm_num [scalar] at n m
  norm_num [rowOK,countRow,demandRow,linear,scalar] at u v
  have hc := enc x hx 1 _ h
  have hd := enc x hx 1 _ k
  norm_num [linear,scalar] at hc hd
  constructor
  · change -top i ≤ ev (state x) (encode 1 (tailAt (i+1)))
    exact (Int.cast_le (R:=ℝ)).mp (by rw [Int.cast_neg]; linarith only [hc,n,u])
  · change bottom i ≤ ev (state x) (encode 1 (tailAt (i+120)))
    exact (Int.cast_le (R:=ℝ)).mp (by linarith only [hd,m,v])

theorem groupValid (x : Val) (hx : Feasible x) (i : Nat) (hi : i ∈ K) :
    Holds (state x) (group i) := by
  obtain ⟨a,h⟩ := groups i hi
  have r := hx.2 _ (fromIndex (xs:=model.rows) a)
  norm_num [rowOK,groupRow,scalar] at r
  change (-1:ℤ) ≤ ev (state x) (encode (-1) (coeffs i))
  apply (Int.cast_le (R:=ℝ)).mp
  rw [enc x hx _ _ h]
  norm_num
  exact r

theorem cost_eq (x : Val) (hx : Feasible x) :
    (ev (state x) objectivePoly : ℝ) = 5000 * objective x := by
  obtain ⟨a,h,ho,hc⟩ := costs
  have r := hx.2 _ (fromIndex (xs:=model.rows) a)
  have name : C 239 = "C0000239" := by native_decide
  unfold objectivePoly objective
  rw [enc x hx _ _ h,ho,hc]
  norm_num [rowOK,costRow,scalar,linear,name] at r ⊢
  linarith only [r]

/- The slot table is only an index hint. We compare the complete key
   before an update, so every step preserves evaluation even on collisions. -/
abbrev Slots := Array Nat × Array (Key × ℤ)

def addAtom (s : Slots) (t : Key × ℤ) : Slots :=
  match s with
  | (pos,terms) =>
    let k := 8*t.1.1+t.1.2
    let i := pos[k]?.getD 0
    if h : i < terms.size then
      if terms[i].1 = t.1 then
        (pos,terms.set i (t.1,terms[i].2+t.2))
      else (pos.setIfInBounds k terms.size,terms.push t)
    else (pos.setIfInBounds k terms.size,terms.push t)

theorem replace_ev (w : State) (p : Poly) (i : Nat) (hi : i < p.length)
    (t : Key × ℤ) (e : p[i].1 = t.1) :
    ev w (p.set i (t.1,p[i].2+t.2)) = ev w p + t.2*w t.1 := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at e ⊢
      simp [e,add_mul]; ring
    | succ i =>
      have hi' : i < p.length := by simpa using hi
      simp only [List.getElem_cons_succ] at e ⊢
      simp only [List.set_cons_succ,ev_cons,ih i hi' e,add_assoc]

theorem addAtom_ev (w : State) (s : Slots) (t : Key × ℤ) :
    ev w (addAtom s t).2.toList = ev w s.2.toList + t.2 * w t.1 := by
  obtain ⟨pos,terms⟩ := s
  simp only [addAtom]
  split
  · split
    · rw [Array.toList_set]
      exact replace_ev w terms.toList _ (by simpa using ‹_ < terms.size›) t (by simpa using ‹_ = t.1›)
    · simp
  · simp

theorem fold_ev (w : State) (p : Poly) (s : Slots) :
    ev w (p.foldl addAtom s).2.toList = ev w s.2.toList + ev w p := by
  induction p generalizing s with
  | nil => simp
  | cons t p ih => simp [ih,addAtom_ev,add_assoc]

def gather (p : Poly) : Poly :=
  (p.foldl addAtom (Array.replicate 44216 0,#[])).2.toList

theorem gather_ev (w : State) (p : Poly) : ev w (gather p) = ev w p := by
  rw [gather,fold_ev]
  simp

def ceiling (a d : ℤ) := -((-a)/d)
theorem rounded (a d : ℤ) (hd : 0 < d) : a ≤ ceiling a d * d := by
  rw [ceiling,neg_mul]
  have h := Int.ediv_mul_le (-a) hd.ne'
  omega

def divide (p : Poly) (d : ℤ) : Poly :=
  p.filterMap fun t =>
    let z := ceiling t.2 d
    if z = 0 then none else some (t.1,z)

theorem divide_ev {w : State} (hw : ∀ k, 0 ≤ w k) (p : Poly) (d : ℤ) (hd : 0 < d) :
    ev w p ≤ ev w (divide p d) * d := by
  induction p with
  | nil => simp [divide]
  | cons t p ih =>
    have h := mul_le_mul_of_nonneg_right (rounded t.2 d hd) (hw t.1)
    rw [mul_right_comm] at h
    rw [ev_cons]
    unfold divide at ih ⊢
    by_cases e : ceiling t.2 d = 0
    · simp only [e,zero_mul] at h
      simp only [List.filterMap_cons,e,ite_true]
      exact (add_le_of_nonpos_left h).trans ih
    · simp only [List.filterMap_cons,e,ite_false,ev_cons,add_mul]
      exact add_le_add h ih

def roundCut (d : Nat) (c : Cut) : Cut :=
  ⟨ceiling c.b (d+1), divide (gather c.p) (d+1)⟩

theorem round_ok {w : State} (hw : ∀ k, 0 ≤ w k) (d : Nat) {c : Cut}
    (h : Holds w c) : Holds w (roundCut d c) := by
  have hd : (0:ℤ) < d + 1 := by omega
  have hm := divide_ev hw (gather c.p) (d+1) hd
  rw [gather_ev] at hm
  have hn := le_trans (show c.b ≤ ev w c.p from h) hm
  unfold Holds roundCut ceiling
  dsimp
  rw [neg_le, Int.le_ediv_iff_mul_le hd,neg_mul]
  exact neg_le_neg hn

def trivialCut : Cut := ⟨0,[]⟩
theorem empty_ok (w : State) : Holds w trivialCut := le_refl _

abbrev Bank := Array Cut
def Ready (w : State) (a : Bank) := ∀ c ∈ a, Holds w c
def fetch (a : Bank) (i : Nat) : Cut := a[i]?.getD trivialCut

theorem fetch_ok {w : State} {a : Bank} (h : Ready w a) (i : Nat) :
    Holds w (fetch a i) := by
  unfold fetch
  cases e : a[i]? with
  | none => exact empty_ok w
  | some c => exact h _ (Array.mem_of_getElem? e)

abbrev Weights := List (Nat × Nat)
def mix (a : Bank) (l : Weights) : Cut :=
  ⟨(l.map fun z => (z.1 : ℤ) * (fetch a z.2).b).sum,
   l.flatMap fun z => times z.1 (fetch a z.2).p⟩

theorem mix_ok {w : State} {a : Bank} (h : Ready w a) (l : Weights) :
    Holds w (mix a l) := by
  induction l with
  | nil => exact empty_ok w
  | cons t l ih =>
    have h1 := mul_le_mul_of_nonneg_left
      (show (fetch a t.2).b ≤ ev w (fetch a t.2).p from fetch_ok h t.2)
      (Int.natCast_nonneg t.1)
    unfold Holds mix at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,ev_app,ev_times]
    exact add_le_add h1 ih

inductive Step where
  | u (i : Nat)
  | d (i : Nat)
  | g (i : Nat)
  | cg (divisor : Nat) (l : Weights)

def nextCut (a : Bank) : Step → Cut
  | .u i => if i ∈ I then upper i else trivialCut
  | .d i => if i ∈ I then demand i else trivialCut
  | .g i => if i ∈ K then group i else trivialCut
  | .cg n l => roundCut (n-1) (mix a l)

theorem next_ok {x : Val} (hx : Feasible x) {a : Bank} (h : Ready (state x) a)
    (s : Step) : Holds (state x) (nextCut a s) := by
  cases s with
  | u i =>
    rw [nextCut]; split
    · exact (pairRows x hx i (by assumption)).1
    · exact empty_ok _
  | d i =>
    rw [nextCut]; split
    · exact (pairRows x hx i (by assumption)).2
    · exact empty_ok _
  | g i =>
    rw [nextCut]; split
    · exact groupValid x hx i (by assumption)
    · exact empty_ok _
  | cg n l => exact round_ok (nonneg x) _ (mix_ok h l)

def run (steps : List Step) (a : Bank) :=
  steps.foldl (fun acc s => acc.push (nextCut acc s)) a

theorem run_ok {x : Val} (hx : Feasible x) (steps : List Step) (a : Bank)
    (h : Ready (state x) a) : Ready (state x) (run steps a) := by
  induction steps generalizing a with
  | nil => exact h
  | cons s steps ih =>
    apply ih
    intro c hc
    rw [Array.mem_push] at hc
    rcases hc with h1|rfl
    · exact h c h1
    · exact next_ok hx h s

def dominates (scale : Nat) (c : Cut) : Bool :=
  (gather (times scale objectivePoly ++ times (-1) c.p)).all (fun t => 0 ≤ t.2)

theorem dom_ok {w : State} (hw : ∀ k, 0 ≤ w k) {c : Cut} (h : Holds w c)
    (scale : Nat) (hc : dominates scale c) :
    c.b ≤ (scale : ℤ) * ev w objectivePoly := by
  have aux (l : Poly) (hl : l.all (fun t => decide (0 ≤ t.2))) : 0 ≤ ev w l := by
    induction l with
    | nil => exact le_refl _
    | cons t l ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl
      rw [ev_cons]
      exact add_nonneg (mul_nonneg hl.1 (hw _)) (ih hl.2)
  have q := aux _ hc
  rw [gather_ev,ev_app,ev_times,ev_times,neg_one_mul] at q
  exact le_trans h (by omega)

/- Each line is a checked step. References are zero based. A CG line gives
   a divisor followed by weight/index pairs. -/
def readWeights : List Nat → Weights
  | a :: i :: tail => (a,i) :: readWeights tail
  | _ => []
def numbers (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?
def readStep (s : String) : Step :=
  match s.splitOn " " with
  | ["U",i] => .u (i.toNat?.getD 0)
  | ["D",i] => .d (i.toNat?.getD 0)
  | ["G",i] => .g (i.toNat?.getD 0)
  | _ => .cg ((numbers s).headD 1) (readWeights (numbers s).tail)

def combine (body weights : String) : Cut :=
  mix (run ((body.splitOn "\n").map readStep) #[]) (readWeights (numbers weights))

theorem combination_ok {x : Val} (hx : Feasible x) (body weights : String) :
    Holds (state x) (combine body weights) := by
  apply mix_ok
  apply run_ok hx
  intro c h
  simp at h

def checked (scale : Nat) (lb : ℤ) (c : Cut) : Prop :=
  0 < scale ∧ ceiling c.b scale = lb ∧ dominates scale c = true

instance (scale : Nat) (lb : ℤ) (c : Cut) : Decidable (checked scale lb c) := by
  unfold checked
  infer_instance

theorem bound {x : Val} (hx : Feasible x) {body weights : String}
    {scale : Nat} {lb : ℤ} (h : checked scale lb (combine body weights)) :
    (lb : ℝ) ≤ 5000 * objective x := by
  obtain ⟨hs,hm,hd⟩ := h
  have h0 : (0:ℤ) < scale := by omega
  have r := dom_ok (nonneg x) (combination_ok hx body weights) scale hd
  have f : lb ≤ ev (state x) objectivePoly := by
    rw [← hm,ceiling,neg_le,Int.le_ediv_iff_mul_le h0,neg_mul,mul_comm]
    exact neg_le_neg r
  rw [← cost_eq x hx]
  exact Int.cast_le.mpr f

-- Instance data
def bodyText := "D 1
10 1 0
D 2
10 1 2
U 3
D 3
D 4
10 1 6
D 5
10 1 8
D 6
10 1 10
U 7
D 7
D 8
10 1 14
D 9
10 1 16
U 10
U 11
D 11
U 12
D 13
10 1 22
U 14
D 15
10 1 25
U 16
D 18
10 1 28
D 19
10 1 30
D 20
10 1 32
D 21
10 1 34
U 22
D 22
D 23
10 1 38
U 24
D 24
D 25
10 1 42
D 26
10 1 44
D 27
D 28
D 29
10 1 48
D 31
U 32
D 32
D 33
10 1 53
D 34
10 1 55
D 35
U 36
D 36
U 37
D 37
D 38
D 39
10 1 63
U 40
D 40
U 41
U 42
D 43
D 44
10 1 70
D 45
10 1 72
D 46
10 1 74
U 47
U 48
D 49
10 1 78
D 50
10 1 80
D 51
10 1 82
U 52
D 52
D 53
10 1 86
U 54
D 55
10 1 89
D 56
10 1 91
D 57
10 1 93
U 58
U 59
D 60
10 1 97
U 61
D 61
U 62
D 63
10 1 102
U 64
D 64
D 65
D 66
10 1 107
U 67
D 67
D 68
10 1 111
U 69
D 69
D 70
10 1 115
U 71
D 72
10 1 118
U 73
D 74
D 75
10 1 122
U 76
D 76
D 77
10 1 126
U 78
D 78
D 80
10 1 130
D 81
10 1 132
U 82
D 83
U 84
D 85
10 1 137
D 86
D 87
10 1 140
D 88
10 1 142
U 89
D 90
10 1 145
D 91
10 1 147
D 92
10 1 149
U 93
D 93
U 94
D 94
D 95
D 96
D 97
10 1 157
U 98
D 98
U 99
D 100
10 1 162
D 101
10 1 164
D 102
10 1 166
D 103
10 1 168
D 104
10 1 170
D 105
10 1 172
D 106
10 1 174
D 107
10 1 176
D 108
10 1 178
D 109
10 1 180
U 111
D 111
D 112
10 1 184
U 113
D 113
D 114
10 1 188
U 115
D 115
D 116
10 1 192
D 117
10 1 194
D 118
10 1 196
D 119
10 1 198
G 841
G 1842
G 1928
G 2015
G 2283
G 2434
G 2486
G 2723
G 2747
G 2752
G 2762
G 4462
G 4552
G 4820
G 4865
G 5065
G 5179
G 5226
G 5388
G 5403
G 5413
G 1123
G 1957
G 2254
G 2643
G 4313
G 4532
G 4699
G 5203
G 839
G 2203
G 2783
U 8
6 5 14 2 232
D 14
3 1 234 1 24
U 26
3 1 44 1 236
U 107
3 2 176 2 238
U 39
3 1 63 1 240
U 119
3 1 198 1 242
2 1 187 1 191
U 66
10 1 125
2 1 245 1 120 1 246
D 12
10 1 248
2 1 11 1 19 1 249 1 23
U 13
3 2 22 2 251
10 1 160
D 99
10 1 254
2 1 158 1 253 1 255 1 228
10 1 234
2 1 249 1 257 1 112
D 42
10 1 259
2 1 56 1 58 1 65 1 260
5 1 44
5 3 44
2 1 262 1 263
U 72
2 1 118
G 1351
2 1 119 1 266 1 267
2 1 24 1 119 1 235 1 268
10 1 52
U 2
2 1 1 1 271 1 52 1 53
2 1 1 1 3 1 270 1 52 1 54 1 272
G 2303
D 17
U 15
2 1 25
5 1 25
2 1 26 1 277 1 278
D 16
2 1 22 1 26 1 280 1 115 1 277 1 278
2 1 275 1 279 1 281
2 1 280 1 279 1 281
2 1 282 1 283
D 62
10 1 285
U 53
5 1 86
D 54
10 1 289
2 1 290 1 289 1 90 1 89 1 286 1 285
2 1 289 1 89 1 285
2 1 87 1 89 1 288 1 292
2 1 88 1 286 1 288 1 291 1 293
D 47
2 1 295 1 91 1 97
2 1 296 1 295
2 1 297 1 295
10 1 61
U 38
G 2792
2 1 299 1 300 1 64 1 186 1 301
U 44
2 1 59 1 66 1 70
10 1 59
10 1 66
2 1 305 1 59 1 306 1 303 1 304
2 1 58 1 303 1 304 1 307
2 1 59 1 71 1 224 1 308
U 57
3 1 93 1 310
2 1 85 1 94 1 93 1 311
2 1 236 1 44 1 49 1 52 1 237 1 264
5 1 63
10 1 5
10 1 13
2 1 5 1 6 1 10
2 1 13 1 6
2 1 318 1 6
2 1 315 1 7 1 11 1 10 1 317 1 319
2 1 315 1 7 1 10 1 316 1 13 1 320
2 1 11 1 10 1 13 1 321
U 83
U 86
U 88
3 1 142 1 325
D 84
2 1 126 1 327 1 137 1 142
2 1 126 1 323 1 137 1 324 1 143 1 214 1 326 1 328
U 102
2 1 259 1 166
2 1 68 1 330 1 166 1 331
2 1 260 1 331 1 332
2 1 259 1 333
2 1 260 1 330 1 333 1 334
U 6
D 48
5 2 337
10 1 20
2 1 234 1 248
2 1 249 1 257 1 234 1 340
2 1 336 1 10 1 339 1 20 1 251 1 22 1 341
2 1 336 1 339 1 23 1 79 1 78 1 265 1 235 1 341 1 250 1 269
2 1 20 1 24 1 118 1 235
2 1 339 1 20 1 265 1 269 1 344
2 1 20 1 265 1 235 1 345
2 1 336 1 10 1 79 1 78 1 287 1 288 1 252 1 338 1 342 1 343 1 346
D 41
10 1 348
10 1 105
G 3193
2 1 348 1 105 1 351
2 1 67 1 104 1 105 1 352
2 1 349 1 348 1 105 1 351 1 352 1 353
2 1 349 1 350 1 354
10 1 295
2 1 73 1 356 1 98 1 298 1 296
2 1 20 1 21 1 257 1 235 1 342
2 1 19 1 24 1 119 1 269 1 346 1 358
10 1 154
U 100
2 1 299 1 61 1 101 1 285 1 360 1 361 1 165 1 210
2 1 299 1 61 1 286 1 210 1 362
2 1 299 1 61 1 285 1 362 1 363
U 50
3 1 80 1 365
2 1 365 1 285 1 366
2 1 60 1 61 1 81 1 285 1 210 1 364 1 367 1 366
2 1 299 1 81 1 101 1 210 1 368
2 1 81 1 285 1 210 1 369
2 1 176
2 1 371
2 1 260 1 259 1 330 1 177 1 176 1 372 1 334
2 1 68 1 330 1 176 1 372 1 335 1 373
U 70
U 118
10 1 114
D 71
G 1207
10 1 378
U 117
G 1832
2 1 190 1 381 1 376 1 382
10 1 191
2 1 378 1 384 1 191 1 195 1 194 1 197
2 1 378 1 383 1 379 1 385
2 1 380 1 378 1 383 1 386
2 1 378 1 379 1 387
U 17
2 1 23 1 22 1 389 1 275 1 377 1 114 1 197 1 387
2 1 22 1 377 1 388 1 390
2 1 377 1 114 1 116 1 115 1 376 1 231 1 388
2 1 22 1 375 1 376 1 231 1 391 1 392
2 1 117 1 378 1 231 1 385
2 1 377 1 114 1 116 1 115 1 197 1 231 1 394
2 1 377 1 375 1 117 1 190 1 195 1 231 1 386 1 395
10 1 187
2 1 31 1 116 1 380 1 397 1 191 1 231 1 244 1 388 1 396
2 1 31 1 377 1 195 1 244 1 396 1 398
10 1 57
U 35
U 43
G 2567
2 1 56 1 55 1 400 1 403
2 1 59 1 66 1 259 1 403 1 404
2 1 401 1 58 1 65 1 402 1 303 1 224 1 405 1 309
2 1 55 1 400 1 306 1 224 1 308 1 406
5 1 254
U 106
2 1 349 1 351 1 352 1 353
2 1 254 1 176 1 215
2 1 349 1 350 1 105 1 161 1 239 1 410 1 354 1 411
2 1 67 1 104 1 255 1 254 1 409 1 238 1 215 1 239 1 408 1 354 1 351
2 1 157 1 161 1 409 1 177 1 215 1 354 1 412 1 351 1 413
2 1 67 1 104 1 254 1 238 1 355 1 413
2 1 349 1 350 1 158 1 161 1 408 1 354 1 414 1 415
2 1 86
2 1 87 1 288 1 417
2 1 10 1 19 1 249 1 22 1 250 1 269 1 358 1 359
U 104
U 109
10 1 183
D 110
2 1 154 1 170 1 423
2 1 423 1 424
2 1 423 1 425
2 1 423 1 426
2 1 180 1 183 1 427
4 1 180 2 421
2 1 153 1 420 1 178 1 421 1 422 1 184 1 428 1 429
G 3416
2 1 431 1 338
2 1 337 1 78 1 432
2 1 79 1 78 1 433
D 89
10 1 435
10 1 62
G 2755
2 1 133 1 132 1 141 1 140
2 1 133 1 140 1 439
2 1 437 1 144 1 435 1 438 1 440
2 1 438 1 440
2 1 437 1 441 1 442
2 1 133 1 435 1 438 1 440
2 1 61 1 437 1 66 1 133 1 140 1 187 1 444 1 442
2 1 61 1 66 1 140 1 187 1 438
2 1 299 1 437 1 306 1 66 1 141 1 435 1 397 1 441 1 446
2 1 300 1 306 1 140 1 436 1 443 1 445 1 447
2 1 306 1 66 1 436 1 448
U 81
2 1 61 1 437 1 306 1 450 1 140 1 187 1 448
2 1 1 1 5 1 6 1 10 1 54 1 53 1 273
U 1
U 33
2 1 453 1 454 1 91 1 273
2 1 1 1 54 1 317 1 452 1 455
U 45
3 2 72 2 457
2 1 13
2 1 316 1 458 1 459
2 1 315 1 5 1 7 1 336 1 316 1 92 1 273 1 460 1 456
2 1 315 1 11 1 54 1 73 1 456 1 461
U 85
U 87
5 1 142
5 3 142
2 1 465 1 466
D 79
10 1 468
10 1 129
2 1 129 1 468 1 227
2 1 470 1 129 1 469 1 471
2 1 129 1 469 1 472
2 1 128 1 129 1 473
U 77
4 1 125 2 124
2 1 137 1 327
4 1 126 2 475
5 4 126
2 1 478 1 479
2 1 125 1 475 1 327 1 137 1 140 1 480
2 1 245 1 120 1 124 1 125 1 475 1 129 1 211 1 227 1 474 1 476 1 477 1 481
2 1 136 1 138 1 137 1 477 1 438
2 1 120 1 125 1 127 1 136 1 463 1 464 1 211 1 227 1 467 1 474 1 482 1 483
2 1 378 1 191 1 194
2 1 380 1 190 1 191 1 381 1 485
U 46
U 56
U 60
2 1 75 1 97
2 1 73 1 356 1 490
2 1 453 1 12 1 273 1 460
2 1 1 1 12 1 53 1 75 1 76 1 488 1 489 1 273 1 491 1 357 1 492
2 1 1 1 457 1 487 1 488 1 98 1 357 1 493
U 18
10 1 280
2 1 26 1 25 1 496 1 280 1 495 1 28
2 1 26 1 280 1 497
2 1 22 1 496 1 495 1 28 1 498
2 1 251 1 496 1 29 1 498 1 278 1 499
2 1 276 1 275 1 498
2 1 26 1 280 1 389 1 29 1 501
2 1 276 1 27 1 275 1 29 1 501
2 1 26 1 496 1 389 1 502 1 503
2 1 11 1 19 1 21 1 26 1 495 1 500 1 504
2 1 227 1 474 1 471
2 1 227 1 474 1 506
2 1 137
2 1 61 1 66 1 137 1 435 1 187
2 1 60 1 300 1 306 1 66 1 133 1 138 1 186 1 509
2 1 66 1 133 1 463 1 510
2 1 133 1 463 1 508 1 509 1 511
2 1 138 1 137 1 324
2 1 513 1 138
U 74
G 4458
G 4460
2 1 121 1 122 1 468
2 1 121 1 212 1 518
2 1 120 1 515 1 121 1 211 1 212 1 516 1 517 1 519
2 1 518 1 519
2 1 515 1 520 1 521
2 1 123 1 122 1 469 1 468 1 522
10 1 135
3 1 137 1 463
2 1 125 1 327 1 137 1 140 1 142
2 1 125 1 126 1 524 1 327 1 463 1 137 1 214 1 513 1 525 1 526
10 1 139
D 82
2 1 125 1 529 1 323 1 138 1 324 1 214 1 525 1 526
2 1 126 1 323 1 528 1 214 1 513 1 525 1 530 1 527
2 1 127 1 134 1 524 1 136 1 463 1 212 1 527 1 531
2 1 121 1 127 1 136 1 214 1 523 1 527 1 532
U 112
2 1 178 1 107
2 1 108 1 107 1 179 1 535
2 1 245 1 535 1 536
2 1 107 1 121 1 125 1 517
2 1 121 1 211 1 516 1 517 1 538
2 1 108 1 107 1 125 1 211 1 516 1 247 1 539
2 1 245 1 125 1 211 1 516 1 247 1 540 1 537
2 1 245 1 125 1 179 1 422 1 534 1 211 1 516 1 537 1 541
2 1 178 1 219 1 535
2 1 125 1 524 1 142 1 214 1 513 1 526
2 1 126 1 524 1 463 1 324 1 214 1 544 1 527
2 1 125 1 524 1 463 1 528 1 142 1 214 1 525 1 526
2 1 126 1 524 1 214 1 525 1 527 1 546
2 1 524 1 214 1 526 1 547
2 1 121 1 324 1 141 1 211 1 226 1 542 1 520 1 543 1 525 1 545 1 516 1 548
2 1 325 1 142 1 438 1 326
2 1 61 1 66 1 125 1 325 1 187 1 214 1 329 1 526 1 544 1 514 1 550
U 97
2 1 348 1 160 1 254
2 1 349 1 105 1 552 1 254 1 228 1 553
2 1 67 1 160 1 254 1 215 1 228 1 553 1 256
2 1 158 1 253 1 175 1 215 1 351 1 228
2 1 349 1 160 1 175 1 228 1 239 1 553 1 556 1 408
2 1 349 1 555 1 557
2 1 67 1 348 1 350 1 215 1 228 1 554 1 372 1 558 1 355
2 1 157 1 160 1 254
2 1 348 1 159 1 254 1 239 1 256 1 408 1 560
5 2 176
2 1 161 1 215 1 355 1 559 1 561 1 562
2 1 550 1 142
10 1 529
2 1 463 1 324 1 530 1 546
2 1 138 1 137 1 544 1 530
2 1 324 1 566 1 567
2 1 134 1 323 1 324 1 325 1 546 1 566
2 1 565 1 524 1 138 1 568 1 569
2 1 299 1 300 1 528 1 436 1 186 1 448 1 512 1 544 1 564 1 570
10 1 155
U 108
5 1 170
2 1 149 1 180 1 574
2 1 360 1 572 1 173 1 573 1 178 1 185 1 184 1 428 1 575
U 116
2 1 127 1 134 1 136 1 214
2 1 134 1 138 1 324 1 526 1 566 1 578
2 1 124 1 136 1 463 1 141 1 566 1 579
2 1 565 1 136 1 138 1 325 1 577 1 192 1 212 1 214 1 544 1 580 1 508
2 1 160 1 254 1 228 1 560
2 1 552 1 256 1 560 1 582
2 1 552 1 254 1 256 1 583
2 1 158 1 228 1 256 1 560 1 583
G 4510
2 1 108 1 246 1 324 1 141 1 242 1 212 1 213 1 214 1 586 1 247
2 1 108 1 126 1 464 1 242 1 214 1 247 1 587
2 1 127 1 141 1 587 1 588
2 1 246 1 324 1 213 1 589
2 1 475 1 134 1 524 1 463 1 324 1 141 1 242 1 212 1 214 1 547 1 580 1 590
2 1 59 1 260 1 259 1 552 1 167 1 175 1 238 1 215 1 256 1 309 1 331
2 1 56 1 58 1 330 1 175 1 238 1 335 1 406 1 592
2 1 245 1 107 1 179 1 543
2 1 108 1 573 1 543 1 594
2 1 245 1 573 1 178 1 595
2 1 179 1 219 1 596 1 535
2 1 178 1 595
G 4533
G 4575
2 1 108 1 123 1 528 1 141 1 213 1 226 1 227 1 599 1 590 1 517 1 600
2 1 336 1 18 1 23 1 234 1 119 1 577 1 192 1 200 1 221 1 359
2 1 67 1 348 1 105 1 177 1 215 1 228 1 355 1 559 1 585
2 1 23 1 25 1 496 1 500
2 1 28
2 1 23 1 26 1 25 1 29 1 604 1 605
4 1 28 2 495
2 1 22 1 495 1 607 1 500
2 1 22 1 26 1 29 1 608 1 605
2 1 26 1 606 1 609
2 1 470 1 469 1 468 1 471
2 1 470 1 468 1 211 1 611
2 1 470 1 471 1 612
2 1 470 1 474 1 613
2 1 469 1 474 1 614
2 1 470 1 474 1 615
2 1 22 1 276 1 496 1 495 1 115 1 187 1 191 1 504
2 1 23 1 27 1 375 1 244 1 284 1 617
2 1 468 1 211 1 227 1 471
2 1 474 1 619
2 1 211 1 227 1 474 1 620
2 1 211 1 227 1 474 1 621
G 2616
U 51
D 58
10 1 625
D 59
10 1 627
2 1 91 1 53
2 1 629 1 53
2 1 625 1 627
2 1 627 1 98 1 630 1 297 1 631
2 1 454 1 488 1 626 1 625 1 628 1 632 1 298
2 1 92 1 628 1 632 1 633
G 1860
3 1 82 1 624
2 1 624 1 635 1 636
2 1 625 1 32
2 1 625 1 201 1 638
5 4 627
2 1 625 1 201 1 640 1 638
2 1 33 1 626 1 641 1 640 1 638
2 1 32 1 624 1 626 1 637 1 642
5 1 82
2 1 83 1 626 1 628 1 201 1 637 1 639 1 643 1 644
2 1 73 1 92 1 95 1 628 1 298 1 634 1 645
2 1 454 1 624 1 626 1 634 1 646
2 1 63 1 66 1 125 1 327 1 137
2 1 240 1 306 1 125 1 131 1 327 1 137 1 143 1 435 1 301 1 467 1 326
2 1 61 1 436 1 187 1 301 1 648 1 467 1 649
2 1 125 1 327 1 137 1 143 1 435 1 467 1 326
2 1 60 1 306 1 66 1 132 1 186 1 651 1 650
2 1 60 1 437 1 240 1 435 1 397 1 650 1 314 1 652
2 1 144 1 444 1 442
2 1 63 1 66 1 140 1 438
2 1 437 1 65 1 66 1 141 1 435 1 241 1 314 1 441 1 655
2 1 66 1 131 1 464 1 654 1 656
2 1 125 1 327 1 137 1 140
2 1 140 1 654
2 1 299 1 144 1 314 1 653 1 657 1 658 1 659
2 1 325 1 436 1 444 1 654 1 326
2 1 306 1 66 1 140 1 144 1 467 1 448 1 326 1 661
U 80
2 1 66 1 131 1 133 1 141 1 144 1 443 1 656
2 1 65 1 663 1 464 1 241 1 448 1 664 1 438
2 1 134 1 524 1 138 1 527 1 531 1 578
2 1 126 1 524 1 137 1 528 1 214 1 513 1 525 1 527 1 546
2 1 246 1 475 1 565 1 141 1 513 1 525 1 526 1 547 1 566 1 667 1 578
2 1 565 1 524 1 463 1 141 1 214 1 438 1 666 1 579 1 668 1 550 1 564
2 1 125 1 475 1 528 1 141 1 214 1 329 1 514 1 580 1 669
2 1 137
2 1 65 1 66 1 246 1 134 1 524 1 142 1 660 1 662 1 665 1 670 1 671
2 1 356 1 298 1 357
U 101
2 1 303 1 253 1 674 1 167 1 166 1 217 1 335
2 1 58 1 306 1 303 1 167 1 409 1 177 1 309 1 335 1 592
3 2 166 2 330
2 1 217 1 309 1 675 1 676 1 677
2 1 330 1 309 1 335 1 675 1 678
2 1 245 1 120 1 246 1 474 1 622 1 476 1 479
2 1 245 1 124 1 474 1 680
U 92
2 1 180 1 183 1 425
2 1 682 1 360 1 171 1 422 1 183 1 218 1 226 1 683 1 600
3 1 152 1 151
10 1 152
G 2765
2 1 686 1 152 1 685 1 687
2 1 108 1 182 1 185 1 219 1 685 1 688
2 1 149 1 178 1 180 1 184 1 683
2 1 151 1 153 1 420 1 573 1 184 1 218 1 219 1 427 1 684 1 689 1 690
5 2 180
2 1 149 1 360 1 171 1 178 1 181 1 422 1 184 1 427 1 692 1 429
2 1 108 1 685 1 536 1 688 1 543
2 1 245 1 686 1 543 1 694 1 692
2 1 360 1 420 1 178 1 181 1 180 1 182 1 184 1 426 1 429
2 1 183 1 184 1 537
2 1 108 1 151 1 360 1 178 1 534 1 695 1 696 1 697
2 1 245 1 178 1 536
2 1 152
2 1 108 1 151 1 219 1 536 1 699 1 700
2 1 108 1 149 1 686 1 360 1 171 1 178 1 421 1 182 1 427 1 695 1 701 1 697
2 1 360 1 185 1 218 1 684 1 691 1 693 1 698 1 702
2 1 245 1 686 1 573 1 219 1 700
2 1 420 1 178 1 216 1 427 1 703 1 704 1 597 1 598
U 20
2 1 32 1 626 1 645
2 1 706 1 83 1 95 1 628 1 645 1 644 1 707
2 1 33 1 32 1 624 1 626 1 644 1 708
2 1 706 1 624 1 628 1 708 1 709
5 1 625
2 1 437 1 240 1 124 1 565 1 141 1 212 1 660 1 449 1 581 1 465 1 438
2 1 131 1 528 1 143 1 144 1 192 1 214 1 329 1 660 1 449 1 665 1 581 1 712
2 1 245 1 120 1 463 1 247 1 622 1 680 1 525
2 1 245 1 120 1 246 1 474 1 622 1 476
2 1 245 1 573 1 219 1 685 1 688
2 1 108 1 184 1 535 1 685 1 683 1 716
2 1 108 1 149 1 360 1 171 1 184 1 219 1 536 1 427 1 684 1 692 1 717 1 699
2 1 108 1 179 1 178 1 183 1 184 1 219
2 1 245 1 149 1 151 1 573 1 178 1 427 1 704 1 719
2 1 108 1 150 1 179 1 181 1 185 1 216 1 427 1 718 1 595 1 704 1 429 1 720
2 1 108 1 149 1 180 1 184 1 429 1 719
2 1 108 1 573 1 422 1 219 1 427 1 718 1 595 1 722
2 1 245 1 150 1 179 1 216 1 721 1 723
2 1 718 1 721 1 723 1 724
2 1 336 1 339 1 21 1 251 1 252
2 1 624 1 625 1 201 1 644 1 708
2 1 33 1 201 1 709 1 727
U 19
2 1 114 1 115 1 378
2 1 114 1 115 1 730
2 1 113 1 114 1 117 1 378
2 1 117 1 731 1 732
2 1 114 1 115 1 117 1 733
2 1 375 1 733 1 734
2 1 495 1 114 1 115 1 380 1 735 1 605
2 1 729 1 114 1 375 1 115 1 189 1 384 1 607 1 736
2 1 116 1 189 1 607 1 737 1 730
2 1 149 1 180 1 429
2 1 150 1 181 1 216 1 218 1 226 1 739
2 1 686 1 152 1 179 1 704
2 1 245 1 219 1 704 1 741
2 1 572 1 573 1 178 1 534 1 218 1 576 1 704 1 740 1 742 1 600 1 428
2 1 25
2 1 26 1 278 1 744
2 1 61 1 81 1 210 1 369
2 1 81 1 80 1 286 1 210 1 746
2 1 101 1 210 1 746 1 366
2 1 60 1 61 1 81 1 101 1 285 1 210 1 370 1 747 1 748
2 1 81 1 749
2 1 625
4 1 627 2 96
2 1 752 1 640
2 1 626 1 628 1 711 1 751 1 753
5 2 625
5 4 32
2 1 755 1 756
2 1 32 1 83 1 625 1 636
2 1 33 1 32 1 626 1 758 1 644
2 1 706 1 83 1 758 1 636 1 759
2 1 33 1 626 1 641 1 638
2 1 757 1 639
2 1 33 1 760 1 761 1 762
2 1 706 1 626 1 638
2 1 83 1 636 1 764 1 751
2 1 33 1 765 1 644
2 1 96 1 757 1 639 1 763 1 766
2 1 33 1 83 1 637 1 767 1 711
2 1 33 1 83 1 626 1 628 1 768 1 708 1 711 1 640 1 753
2 1 96 1 708 1 754 1 769
U 29
2 1 4 1 5 1 316 1 270 1 72 1 92 1 273 1 462
2 1 453 1 3 1 458
2 1 10 1 12 1 13 1 771 1 54 1 73 1 273 1 322 1 462 1 772 1 773
2 1 128 1 140 1 616
2 1 299 1 61 1 286 1 285 1 370 1 746
2 1 108 1 682 1 360 1 420 1 178 1 421 1 422 1 226 1 427 1 722 1 600
2 1 108 1 149 1 171 1 178 1 181 1 182 1 427 1 777
2 1 153 1 171 1 178 1 422 1 184 1 216 1 218 1 226 1 427 1 600
2 1 686 1 171 1 421 1 180 1 219 1 704 1 779 1 429 1 719
2 1 108 1 420 1 573 1 184 1 216 1 218 1 219 1 226 1 600 1 779
2 1 150 1 360 1 179 1 178 1 534 1 184 1 218 1 427 1 781 1 780
2 1 245 1 686 1 153 1 573 1 421 1 427 1 718 1 430 1 780 1 778 1 782
U 95
2 1 784 1 420 1 185 1 218 1 219 1 430 1 576 1 781 1 780 1 742 1 782
2 1 153 1 421 1 422 1 185 1 430 1 704 1 778 1 783 1 785 1 428
G 2731
2 1 87 1 290 1 90 1 89 1 294 1 787
U 55
2 1 789 1 101 1 294 1 787 1 788
2 1 90 1 787 1 788 1 790
10 1 337
U 49
2 1 77 1 793 1 87 1 433 1 434 1 288
2 1 78 1 85 1 88 1 789 1 285 1 294 1 787 1 794
2 1 77 1 84 1 286 1 294 1 787 1 434 1 795
2 1 792 1 434 1 796 1 791
2 1 84 1 290 1 90 1 286 1 434 1 791 1 797
U 105
2 1 108 1 149 1 179 1 180 1 595 1 429
2 1 108 1 149 1 181 1 218 1 227 1 599 1 595 1 800
2 1 151 1 421 1 180 1 184 1 218 1 219 1 704 1 722
2 1 151 1 360 1 420 1 178 1 181 1 422 1 218 1 219 1 427 1 802
2 1 149 1 686 1 153 1 181 1 218 1 802 1 803
2 1 686 1 573 1 718 1 430 1 704 1 721 1 804
2 1 682 1 686 1 173 1 183 1 534 1 216 1 218 1 427 1 718 1 576 1 801 1 805
2 1 216 1 218 1 801 1 600
2 1 420 1 799 1 178 1 182 1 185 1 184 1 216 1 742 1 705 1 806 1 428 1 807
G 4756
2 1 529 1 142 1 809
2 1 323 1 142 1 810
2 1 565 1 524 1 143
2 1 565 1 142 1 811 1 812
2 1 134 1 326 1 812 1 438
2 1 143 1 813 1 814
2 1 134 1 143 1 813 1 815
2 1 513 1 528
2 1 143 1 142 1 467 1 438 1 326
2 1 143 1 438 1 818
2 1 565 1 463 1 324 1 325 1 816 1 817 1 508 1 819
2 1 108 1 127 1 128 1 565 1 463 1 213 1 820 1 484 1 591 1 616
2 1 245 1 150 1 422 1 534 1 216 1 721 1 723
2 1 360 1 178 1 181 1 183 1 218 1 427 1 718 1 780 1 742 1 805 1 822
2 1 108 1 150 1 420 1 534 1 723 1 804 1 742 1 823 1 783 1 725
2 1 327 1 137 1 142
2 1 127 1 323 1 137 1 324 1 142 1 214 1 478 1 825
2 1 127 1 524 1 137 1 528 1 142 1 214 1 476 1 479 1 825
2 1 126 1 138 1 525
2 1 246 1 524 1 528 1 826 1 827 1 828
2 1 254 1 176 1 351
2 1 105 1 253 1 228 1 239 1 256 1 351
2 1 104 1 105 1 552 1 253 1 254 1 585 1 831
2 1 349 1 157 1 409 1 238 1 215 1 239 1 256 1 355 1 560 1 830 1 831 1 832
2 1 104 1 158 1 161 1 177 1 239 1 831
2 1 105 1 228 1 583 1 831 1 832 1 834
2 1 348 1 71 1 160 1 166 1 215 1 217 1 335 1 374 1 563 1 584 1 675 1 411
2 1 552 1 161 1 175 1 217 1 355 1 833 1 835 1 836
2 1 350 1 160 1 166 1 409 1 238 1 217 1 228 1 355 1 416 1 584 1 837
2 1 245 1 686 1 178 1 597 1 742
2 1 108 1 686 1 171 1 181 1 218 1 704 1 806 1 743 1 786 1 839
2 1 496 1 389 1 282 1 283
2 1 31 1 377 1 114 1 116 1 115 1 380 1 731
2 1 22 1 31 1 377 1 114 1 116 1 284 1 842
2 1 23 1 26 1 27 1 31 1 114 1 117 1 498 1 733 1 843 1 734
2 1 23 1 276 1 495 1 380 1 384 1 197 1 843 1 396 1 844 1 735 1 392
2 1 378 1 195 1 194 1 379 1 486
2 1 114 1 187 1 194
2 1 117 1 191 1 376 1 387
2 1 380 1 381 1 388 1 848
2 1 378 1 191 1 231 1 849 1 846 1 379
2 1 113 1 115 1 397 1 187 1 190 1 231 1 735 1 846 1 847 1 850
2 1 280 1 729 1 114 1 187 1 194 1 197 1 393 1 399 1 486
2 1 251 1 496 1 377 1 384 1 381 1 841 1 845 1 399 1 618 1 851 1 745 1 852
2 1 23 1 389 1 729 1 116 1 381 1 376 1 244 1 735 1 393 1 618 1 745 1 853
2 1 251 1 27 1 377 1 117 1 384 1 231 1 244 1 399 1 379 1 853 1 854
2 1 60 1 65 1 133 1 464 1 397 1 449 1 451
2 1 61 1 300 1 464 1 436 1 397 1 187 1 856
G 1929
2 1 495 1 28 1 607
2 1 251 1 22 1 26 1 610
2 1 276 1 280 1 29 1 859 1 278 1 860
2 1 11 1 339 1 249 1 23 1 276 1 27 1 495 1 250 1 607 1 726 1 859 1 861
D 10
10 1 863
U 68
2 1 10 1 864 1 20 1 21 1 793 1 78 1 111 1 200 1 221 1 235 1 258
2 1 10 1 339 1 251 1 865 1 200 1 221 1 269 1 359 1 866
2 1 864 1 339 1 24 1 865 1 265 1 235 1 250 1 258 1 269 1 419 1 867
2 1 20 1 77 1 119 1 200 1 221 1 235 1 258 1 269 1 359 1 432 1 434 1 868
2 1 336 1 19 1 23 1 79 1 250 1 258 1 867 1 868
2 1 24 1 235 1 745
2 1 300 1 65 1 66 1 141 1 144 1 449
2 1 60 1 61 1 144 1 187 1 451 1 872 1 857
2 1 323 1 463 1 214 1 544 1 438 1 579 1 550 1 564
2 1 137 1 544 1 547 1 666 1 579
2 1 246 1 475 1 565 1 323 1 544 1 525 1 669 1 874 1 875
2 1 246 1 475 1 323 1 138 1 137 1 436 1 214 1 241 1 662 1 512 1 514 1 672
2 1 60 1 528 1 464 1 325 1 142 1 662 1 514 1 571 1 876 1 672 1 877
2 1 108 1 121 1 150 1 181 1 218 1 219 1 542 1 517 1 429
2 1 108 1 682 1 421 1 211 1 542 1 516 1 879
2 1 529 1 138 1 324 1 142 1 514 1 525
2 1 524 1 463 1 324 1 142 1 525 1 881
2 1 123 1 134 1 323 1 136 1 141 1 242 1 212 1 601 1 517 1 826 1 882
2 1 565 1 524 1 463 1 528 1 325 1 544 1 570
2 1 463 1 528 1 141 1 212 1 214 1 243 1 884 1 591 1 601 1 882 1 883
2 1 475 1 565 1 136 1 214
2 1 108 1 125 1 565 1 138 1 141 1 142 1 199 1 212 1 214 1 247 1 591 1 886
2 1 246 1 136 1 141 1 325 1 199 1 213 1 525 1 883 1 885 1 887
2 1 246 1 136 1 138 1 137 1 141 1 325 1 199 1 213 1 883 1 885 1 887
2 1 149 1 181 1 180 1 184 1 430
2 1 251 1 22 1 280 1 252 1 610 1 861
2 1 108 1 464 1 325 1 199 1 212 1 213 1 591 1 715 1 821 1 885 1 888
2 1 259
2 1 360 1 154 1 572 1 330 1 166 1 179 1 181 1 576 1 723 1 705 1 893 1 331
2 1 624 1 708 1 638
2 1 625 1 96 1 201 1 895 1 636
2 1 95 1 96 1 195 1 201 1 213 1 231 1 243 1 728 1 896
G 411
2 1 60 1 125 1 127 1 524 1 136 1 463 1 142 1 436 1 186 1 672 1 877 1 898
10 1 85
G 382
2 1 75 1 290 1 90 1 285 1 901 1 291
2 1 3 1 75 1 85 1 290 1 90 1 901 1 292 1 291
2 1 84 1 101 1 292 1 291 1 902 1 903
2 1 271 1 487 1 291 1 904 1 292
2 1 900 1 286 1 905
2 1 900 1 89 1 286 1 906
2 1 73 1 75 1 76 1 290 1 90 1 901 1 904 1 490
2 1 271 1 457 1 356 1 81 1 900 1 98 1 210 1 908 1 746
2 1 365 1 85 1 89 1 97 1 286 1 210 1 746
2 1 75 1 365 1 84 1 289 1 89 1 98 1 286 1 907 1 909 1 910
2 1 378 1 384 1 194 1 376 1 486 1 379
2 1 380 1 384 1 191 1 195 1 379 1 912
2 1 378 1 195 1 194 1 486 1 379
2 1 384 1 913 1 379 1 914
2 1 108 1 120 1 124 1 179 1 542 1 880
2 1 457 1 76 1 490
2 1 356 1 489 1 917
2 1 315 1 5 1 316 1 51 1 457 1 487 1 98 1 273 1 357 1 462 1 917
2 1 72 1 75 1 295
2 1 73 1 72 1 75 1 74 1 356 1 920
10 1 423
2 1 686 1 178 1 421 1 180 1 183 1 219 1 804
2 1 149 1 420 1 573 1 922 1 182 1 183 1 718 1 705 1 725 1 923
2 1 150 1 179 1 181 1 184 1 216 1 723 1 705 1 839 1 924
2 1 682 1 171 1 573 1 178 1 181 1 180 1 226 1 740 1 723 1 705
U 5
2 1 336 1 339 1 21 1 26 1 496 1 116 1 115 1 250 1 284 1 726 1 278
2 1 336 1 339 1 249 1 375 1 115 1 250 1 252 1 745 1 928
2 1 927 1 21 1 251 1 24 1 27 1 389 1 900 1 284 1 359 1 419 1 726 1 929
2 1 927 1 10 1 19 1 280 1 900 1 115 1 250 1 252 1 284 1 929
2 1 10 1 339 1 249 1 22 1 257 1 496 1 115 1 250 1 419 1 930 1 931
2 1 336 1 339 1 21 1 23 1 22
2 1 249 1 496 1 116 1 419 1 745 1 932 1 933
2 1 365 1 85 1 286 1 285 1 210 1 746
2 1 306 1 129 1 327 1 137 1 142 1 186 1 208 1 451 1 857
U 114
2 1 23 1 22 1 26 1 113 1 114 1 115 1 735 1 610 1 737 1 738
2 1 21 1 27 1 280 1 113 1 114 1 250 1 284 1 505 1 738 1 938 1 745
2 1 24 1 377 1 114 1 937 1 384 1 194 1 419 1 610 1 939 1 871 1 932 1 915
G 2281
2 1 105 1 106 1 941
2 1 106 1 941 1 942
2 1 942 1 943
10 1 106
2 1 350 1 945 1 106 1 944
2 1 350 1 944 1 946
2 1 104 1 105 1 947 1 941
2 1 106 1 948
2 1 350 1 105 1 106 1 947 1 948
2 1 104 1 106 1 949 1 950
2 1 105 1 949
2 1 949 1 941 1 952
2 1 105 1 953
2 1 105 1 951 1 941 1 954
2 1 377 1 187 1 190 1 486 1 737 1 738
2 1 29 1 28 1 113 1 114 1 116 1 380 1 937 1 195 1 244 1 956
2 1 28 1 729 1 113 1 397 1 937 1 190 1 194 1 399 1 486 1 738 1 859 1 957
2 1 56 1 58 1 65 1 68 1 303 1 308 1 309
U 23
10 1 41
U 25
10 1 50
10 1 100
10 1 110
2 1 39 1 38 1 40 1 41 1 43 1 100 1 203
2 1 38 1 41 1 230
2 1 960 1 40 1 962 1 99 1 100 1 203 1 967 1 966
2 1 38 1 41 1 50 1 100 1 110 1 230
2 1 963 1 965 1 110 1 230 1 969 1 966
2 1 963 1 110 1 230 1 966 1 970
2 1 965 1 110 1 230 1 966 1 971
2 1 960 1 40 1 41 1 99 1 230 1 966
2 1 960 1 99 1 230 1 966 1 973
2 1 41 1 43 1 100 1 965 1 203 1 967 1 969 1 970
2 1 39 1 41 1 43 1 964 1 965 1 110 1 230 1 968 1 975
2 1 960 1 50 1 965 1 203 1 966 1 968 1 975
2 1 39 1 41 1 99 1 203 1 968
2 1 39 1 38 1 41 1 962 1 100 1 965 1 110 1 203 1 976 1 972 1 977 1 978
2 1 39 1 40 1 964 1 965 1 110 1 203 1 230 1 966 1 968 1 972 1 974 1 979
2 1 40 1 963 1 109 1 980
2 1 960 1 109 1 110 1 203 1 981
2 1 50 1 110 1 222
2 1 39 1 41 1 43 1 50 1 99 1 110 1 982 1 983
2 1 39 1 41 1 962 1 963 1 50 1 99 1 109 1 982
2 1 962 1 50 1 984 1 985
2 1 960 1 961 1 41 1 50 1 110 1 203 1 230 1 986
2 1 39 1 40 1 41 1 203 1 230 1 986
2 1 41 1 99 1 110 1 203 1 230 1 988
2 1 963 1 965 1 110 1 986 1 989
2 1 965 1 110 1 988 1 990
2 1 39 1 40 1 109 1 991 1 987
2 1 960 1 40 1 222 1 987 1 992
2 1 3 1 457 1 76 1 489 1 294 1 908 1 370 1 907 1 776 1 288
2 1 76 1 365 1 789 1 98 1 101 1 294 1 908 1 370 1 746 1 907 1 911 1 994
2 1 3 1 76 1 365 1 900 1 101 1 746 1 776 1 288 1 995
2 1 389 1 113 1 380 1 191 1 393 1 399 1 618 1 738 1 956 1 913 1 855 1 379
2 1 710 1 627
2 1 710 1 770 1 998
2 1 66 1 84 1 101 1 140 1 397 1 451 1 750 1 935
2 1 299 1 300 1 144 1 370 1 449 1 1000
2 1 271 1 60 1 457 1 75 1 365 1 290 1 98 1 294 1 746 1 909 1 995
2 1 73 1 84 1 90 1 210 1 294 1 776 1 918 1 995 1 901
2 1 271 1 900 1 294 1 370 1 746 1 909 1 911 1 1003
2 1 76 1 81 1 290 1 90 1 935 1 1002 1 1004
4 1 110 2 109
2 1 105 1 106 1 951 1 1006
2 1 105 1 106 1 109 1 951 1 1007
2 1 109 1 951 1 1007
2 1 955 1 951
2 1 106 1 1008 1 1009 1 1010
2 1 626 1 708 1 710 1 711 1 770 1 644
2 1 336 1 339 1 249 1 257 1 234 1 235 1 726
2 1 336 1 339 1 865 1 377 1 235 1 250 1 726 1 1013
2 1 23 1 22 1 27 1 389 1 195 1 244 1 393 1 854 1 855
2 1 496 1 280 1 114 1 397 1 194 1 399 1 854 1 915 1 1015
2 1 249 1 26 1 31 1 865 1 114 1 375 1 197 1 235 1 1016 1 1014
2 1 1 1 271 1 13 1 85
2 1 453 1 3 1 12 1 84 1 85 1 1018
2 1 3 1 13 1 900 1 1019
2 1 271 1 85 1 1020
2 1 1 1 3 1 316 1 13 1 900 1 1021
U 4
3 1 6 1 1023
2 1 7 1 6 1 85 1 1024
2 1 1 1 3 1 1023 1 13 1 84 1 1025
2 1 3 1 7 1 13 1 457 1 460 1 1026
G 444
2 1 3 1 4 1 7 1 11 1 13 1 84 1 460 1 1028 1 1026
2 1 72 1 74 1 295
2 1 3 1 5 1 7 1 10 1 13 1 487 1 356 1 85 1 460 1 1030 1 1026
2 1 315 1 5 1 336 1 73 1 76 1 1029 1 1031
2 1 5 1 7 1 316 1 73 1 75 1 356 1 460 1 1022 1 1026 1 1027 1 1032
2 1 453 1 271 1 11 1 270 1 72 1 487 1 76 1 84 1 92 1 273 1 462 1 1033
2 1 271 1 13 1 270 1 73 1 76 1 900 1 97 1 462 1 494 1 1028 1 1034 1 773
2 1 315 1 5 1 12 1 488 1 98 1 462 1 494 1 673 1 920 1 917
2 1 315 1 771 1 270 1 488 1 273 1 322 1 1034 1 920 1 1035 1 774 1 1036
2 1 271 1 54 1 273
2 1 0 1 1
2 1 1 1 271 1 1039
2 1 3 1 13 1 85 1 1040
3 2 53 2 454
2 1 271 1 1040 1 1042 1 1038
2 1 3 1 454 1 273
2 1 1 1 51 1 53 1 273 1 298 1 494 1 920 1 1044 1 917
2 1 4 1 10 1 12 1 489 1 273 1 1037 1 1045 1 1038
2 1 6 1 13 1 270 1 454 1 298 1 462 1 774 1 1037 1 1041 1 921 1 1043 1 1046
2 1 7 1 11 1 12 1 13 1 454 1 97 1 462 1 1037 1 918 1 921 1 1038 1 1047
2 1 28 1 380 1 189 1 195 1 213 1 231 1 243 1 244 1 252 1 738 1 913 1 958
U 21
10 1 46
G 2090
2 1 34 1 44 1 46
2 1 1050 1 1051 1 46 1 237 1 1052 1 1053
2 1 34 1 44 1 1054
2 1 45 1 158 1 157 1 160 1 228 1 585 1 1054 1 1055
2 1 45 1 158 1 161 1 585 1 1055 1 1056
3 1 34 1 1050
2 1 35 1 206 1 1058
U 27
2 1 35 1 45 1 1060 1 46 1 1053
2 1 157 1 160 1 254 1 1053 1 1059 1 1061
2 1 46 1 105 1 254 1 228 1 1059 1 1058 1 1062
2 1 236 1 350 1 158 1 253 1 237 1 1059 1 256 1 1062 1 1063
2 1 1050 1 236 1 350 1 105 1 552 1 253 1 161 1 254 1 228 1 1053 1 256 1 1064
2 1 35 1 46 1 104 1 159 1 254 1 228 1 1065
2 1 222 1 34
2 1 45 1 104 1 157 1 160 1 1066 1 1067 1 1055
2 1 45 1 254 1 584 1 1066 1 1068
2 1 236 1 105 1 253 1 256 1 584 1 1057 1 1069
2 1 34 1 45 1 44 1 158 1 157 1 160 1 228 1 585 1 1052 1 1055
2 1 34 1 44 1 105 1 237 1 256 1 584 1 1071
2 1 108 1 126 1 528 1 212 1 581 1 601 1 681 1 525 1 714 1 829 1 885
2 1 271 1 61 1 76 1 81 1 84 1 370 1 746 1 288 1 995
2 1 271 1 61 1 457 1 789 1 286 1 294 1 746 1 750 1 288 1 918 1 1074 1 1003
4 1 337 2 77
2 1 35 1 34 1 44 1 46 1 228 1 584 1 1071 1 1070
2 1 1023 1 9 1 11 1 54 1 76 1 488 1 489 1 322 1 462 1 494 1 1035 1 774
2 1 11 1 488 1 489 1 322 1 462 1 1035 1 1078 1 318
2 1 315 1 11 1 316 1 13 1 270 1 76 1 84 1 273 1 1079 1 919
2 1 114 1 380 1 486 1 915
2 1 23 1 22 1 496 1 280
2 1 23 1 280 1 1082
2 1 35 1 34 1 37 1 222 1 1058
2 1 36 1 37 1 1058 1 1084
10 1 37
2 1 34 1 37 1 45 1 222 1 237
2 1 1050 1 34 1 1086 1 1087
2 1 45 1 1085 1 1088
2 1 1050 1 1086 1 45 1 1089 1 1052 1 1058
2 1 35 1 34 1 41 1 236 1 52 1 350 1 105 1 254 1 1089 1 1057 1 1077 1 1090
2 1 1050 1 1086 1 255 1 254 1 237 1 256 1 1089 1 1071 1 1070
2 1 1086 1 1051 1 350 1 552 1 254 1 237 1 256 1 1089 1 1070 1 1072
2 1 35 1 236 1 270 1 52 1 104 1 159 1 161 1 313 1 1092 1 1093
2 1 90 1 294 1 434 1 798
2 1 792 1 290 1 89 1 432 1 794 1 1095
2 1 789 1 294 1 434 1 798
2 1 79 1 90 1 101 1 1096 1 1097 1 432
U 34
2 1 1099 1 55 1 61 1 261 1 309 1 959
2 1 59 1 60 1 61 1 65 1 402 1 71 1 1100
2 1 67 1 104 1 552 1 254 1 228 1 239 1 584 1 352
2 1 157 1 161 1 416 1 584 1 1102
2 1 349 1 161 1 355 1 416 1 584 1 1102
2 1 59 1 61 1 260 1 224 1 407
2 1 56 1 65 1 68 1 402 1 224 1 1105 1 1100
2 1 151 1 153 1 182 1 218 1 718 1 785 1 725 1 924
2 1 150 1 686 1 799 1 573 1 178 1 185 1 218 1 576 1 597 1 1107
2 1 108 1 150 1 360 1 171 1 421 1 182 1 219 1 598 1 1108
2 1 315 1 5 1 12 1 53 1 357 1 462 1 494
2 1 453 1 11 1 454 1 98 1 100 1 106 1 110 1 1034 1 1110 1 772 1 1035 1 1044
2 1 3 1 454 1 100 1 106 1 110 1 273 1 1038
2 1 1 1 336 1 454 1 457 1 487 1 357 1 774 1 1111 1 1037 1 919 1 1112
2 1 315 1 336 1 494 1 774 1 1111 1 1113
2 1 45 1 46 1 159 1 228 1 585 1 1071
2 1 35 1 350 1 253 1 584 1 585 1 1057 1 1077 1 1115
2 1 251 1 377 1 114 1 397 1 194 1 231 1 399 1 486 1 738 1 915 1 997
2 1 453 1 0 1 271 1 316 1 13 1 60 1 81 1 286 1 370 1 1041 1 935
2 1 161 1 238 1 228 1 584 1 585 1 1102
2 1 157 1 159 1 175 1 256 1 416 1 584
2 1 1050 1 350 1 175 1 177 1 256 1 1119 1 1057 1 1070 1 1072 1 1115 1 1103 1 1120
2 1 348 1 161 1 175 1 215 1 256 1 1119 1 1103
G 374
2 1 1099 1 58 1 306 1 255 1 254 1 207 1 256 1 335 1 374 1 1123 1 1103 1 1104
2 1 21 1 27 1 495 1 28 1 250 1 505
2 1 249 1 26 1 389 1 28 1 250 1 284 1 841 1 1125 1 744
2 1 339 1 249 1 280 1 29 1 116 1 726 1 1126 1 932 1 934
2 1 19 1 251 1 116 1 937 1 191 1 250 1 419 1 486 1 956 1 957 1 891 1 934
2 1 115 1 189 1 381 1 250 1 284 1 486 1 956 1 1127 1 1128
2 1 66 1 224 1 374 1 407
5 1 34
U 75
2 1 120 1 122 1 468 1 211 1 520 1 516 1 517
2 1 120 1 515 1 121 1 1132 1 469 1 211 1 212 1 516 1 1133 1 517
U 79
2 1 121 1 1135 1 212 1 1134
2 1 120 1 515 1 123 1 211 1 1134 1 516 1 517 1 1136
2 1 21 1 26 1 27 1 495 1 486 1 610 1 726 1 891 1 915 1 1128 1 1129 1 607
2 1 105 1 106 1 955 1 1011
2 1 105 1 106 1 1009 1 1011
2 1 1139 1 1140
2 1 46 1 50 1 1009 1 1140
2 1 50 1 202 1 205 1 206 1 223 1 954 1 1141 1 1142
2 1 83 1 628 1 711 1 728 1 998
2 1 751 1 1144
2 1 83 1 626 1 711 1 635 1 1145
2 1 626 1 711 1 770 1 999 1 631 1 751
2 1 706 1 710 1 728 1 999 1 1012 1 1146 1 631 1 1147
2 1 710
2 1 706 1 728 1 631 1 751
2 1 83 1 999 1 635 1 631 1 1149 1 1150
2 1 706 1 95 1 728 1 1147 1 1151
2 1 1141
2 1 105 1 951 1 954 1 1009
2 1 230 1 100
2 1 964 1 100 1 941 1 1155
2 1 1009
2 1 964 1 105 1 230 1 1009 1 1157 1 1155
2 1 964 1 1156 1 1158
2 1 1154 1 1159
2 1 37 1 41 1 54 1 964 1 100 1 945 1 106 1 965 1 273 1 1052 1 1112
2 1 626 1 711 1 769 1 770
2 1 624 1 628 1 728 1 1162 1 631
4 1 70 2 303
2 1 59 1 309 1 1164
2 1 5 1 336 1 12 1 487 1 900 1 85 1 98 1 273 1 494 1 1037
2 1 82 1 710 1 711 1 644
2 1 33 1 83 1 710 1 770 1 640
2 1 83 1 95 1 644 1 1144 1 999 1 1167 1 1168
2 1 33 1 628 1 711 1 1144 1 999 1 1169
2 1 96 1 711 1 770 1 1144 1 999
2 1 1144 1 1170 1 1149 1 644 1 1171
2 1 108 1 573 1 178 1 597
2 1 572 1 420 1 799 1 182 1 576 1 705 1 824 1 840 1 890 1 1173 1 925
2 1 686 1 572 1 178 1 421 1 227 1 718 1 785 1 743 1 824 1 599 1 1173 1 429
2 1 150 1 173 1 180 1 218 1 786 1 808 1 824 1 685 1 1175
2 1 178 1 597
2 1 420 1 422 1 183 1 534 1 216 1 227 1 599 1 1174 1 685 1 1176 1 1177
2 1 70
2 1 59 1 71 1 309 1 1179
2 1 58 1 306 1 303 1 308 1 1180
2 1 487 1 356 1 789 1 210 1 294 1 288 1 935 1 1003 1 996
2 1 46 1 50 1 206
2 1 126 1 327 1 138 1 525
2 1 626 1 631 1 1148 1 1171
G 2510
2 1 628 1 710 1 711 1 728 1 1148 1 1185 1 1163 1 1186
2 1 377 1 116 1 380
2 1 360 1 171 1 799 1 180 1 183 1 534 1 218 1 576 1 429 1 1109
2 1 33 1 628 1 1162 1 1151
2 1 33 1 95 1 1144 1 999 1 631 1 1190
2 1 1099 1 55 1 457 1 76 1 626 1 96 1 261 1 309 1 959 1 1152 1 1163 1 1191
2 1 120 1 515 1 121 1 211 1 212 1 516 1 517 1 1137
2 1 38 1 41 1 99 1 1160
2 1 964 1 1160
2 1 39 1 40 1 41 1 964 1 941 1 1194 1 1195
2 1 105 1 1157
2 1 38 1 41 1 105 1 1197
2 1 960 1 961 1 41 1 105 1 1197 1 1198 1 1195
2 1 201 1 770 1 1012 1 1152
2 1 624 1 96 1 999 1 1191
4 1 0 10 453
7 1 2 10 271
7 1 5 10 4
9 1 6 10 1023
4 1 8 10 927
2 1 10 10 336
4 1 13 10 12
8 1 14 10 232
U 9
6 1 16 10 1210
1 1 863 10 18
2 1 20 10 19
5 1 248 10 21
5 1 22 10 251
6 1 234 10 24
10 1 25 10 276
9 1 280 10 27
11 1 275 10 389
8 1 28 10 495
5 1 30 10 729
7 1 32 10 706
9 1 34 10 1050
5 1 37 10 36
9 1 38 10 960
9 1 41 10 40
6 1 42 10 962
9 1 44 10 236
U 28
1 1 47 10 1229
5 1 48 10 771
D 30
U 30
9 1 1232 10 1233
3 1 52 10 51
5 1 53 10 454
4 1 55 10 1099
1 1 57 10 401
10 1 59 10 58
2 1 61 10 60
1 1 62 10 300
9 1 63 10 240
6 1 66 10 65
10 1 348 10 67
8 1 259 10 68
1 1 69 10 402
8 1 70 10 303
5 1 72 10 457
2 1 74 10 487
5 1 295 10 76
8 1 337 10 77
2 1 78 10 793
9 1 80 10 365
9 1 82 10 624
2 1 85 10 84
10 1 86 10 287
2 1 289 10 88
8 1 89 10 789
8 1 91 10 488
9 1 93 10 310
10 1 625 10 95
7 1 627 10 96
7 1 97 10 489
5 1 100 10 99
4 1 285 10 101
U 63
10 1 102 10 1266
4 1 105 10 104
U 65
12 1 106 10 1269
5 1 107 10 245
8 1 110 10 109
4 1 111 10 865
2 1 114 10 113
7 1 115 10 375
5 1 378 10 117
10 1 118 10 265
D 73
11 1 1278 10 120
3 1 122 10 1132
8 1 125 10 124
7 1 126 10 475
3 1 129 10 128
11 1 468 10 1135
6 1 130 10 663
6 1 132 10 450
9 1 529 10 134
1 1 135 10 323
11 1 327 10 136
6 1 137 10 463
1 1 139 10 324
2 1 140 10 464
9 1 142 10 325
6 1 435 10 144
U 90
2 1 145 10 1295
U 91
3 1 147 10 1297
2 1 149 10 682
6 1 152 10 151
2 1 154 10 153
1 1 155 10 784
U 96
1 1 156 10 1303
10 1 157 10 552
4 1 160 10 159
10 1 254 10 161
10 1 162 10 361
9 1 164 10 674
5 1 166 10 330
U 103
2 1 168 10 1311
10 1 170 10 420
2 1 172 10 799
10 1 174 10 409
8 1 176 10 238
8 1 178 10 573
8 1 180 10 421
U 110
12 1 423 10 1319
9 1 183 10 182
10 1 184 10 534
2 1 187 10 186
9 1 188 10 937
3 1 191 10 190
6 1 192 10 577
2 1 194 10 381
9 1 196 10 376
9 1 198 10 242"

def finalWeights := "440559985343770168642921292246540 1 61100858847141823855991062710620 3 518571824760143582963434445372640 4 77038018063424785936470984748720 5 309977343089907659251295825858220 7 59038374887358970334448324011360 9 1180656757273056026641274497460280 11 452979456478885038054920230814260 12 24935821722211688785992231471900 13 461495817864645447840753297438180 15 11373584917142599753650621547920 17 137852319934618162450952552024180 18 1605383779786960366734262583148620 19 164092167291471810201660779691480 20 23161121985181713286239844957420 21 136645063831592822219907749778780 23 378784741744800277306515417666920 24 192248974334390911785719760133660 26 413096806050065925118832559571780 27 102969440033077035068991290597060 29 29681478138902171715232513270220 31 105220205967764785708093769931440 33 18075080041466787040718630507900 35 37629869148851185666270727995430 34 35833085248290767715727442266690 36 7576075637086014778824398503340 37 99046652363068988879112488019220 39 125561599234812015797662056000 38 53738384902545622115280828548980 40 88919007333668524790255682847100 41 82578633774791371281502729157260 43 66683191274260297862542147553510 45 4242511289946539415362746405590 44 5142689998645623557330155682880 46 5418172669687499980047213595470 47 516661645275560362851857626605730 49 47663777273141997800351884846160 50 652874692622255070237554743330400 51 30755599865369495551844394871390 52 172190194675233385526955057321540 54 53141142881595402874837685652800 56 353192863667545772577485950900 55 35422105844333470317806165504470 57 9382346927617110155482732208800 58 5789534218914955361223666660940 59 913209228363000263035082396696260 60 100272877956007449343437452917420 61 63423492737429243019939681781848 62 271902852444626803297147007631660 64 389929202073327223458283715575600 65 717950161873843346585870432880 66 160960530356180812435205155180542 67 289558677271871063533509051447760 68 7824153818601599269289609650722 69 361476245812101044073627818053500 71 368598704471256213035688581160640 73 444267399122355363293571756690480 75 678387471496370404992514450173220 76 85904844168033099453198441780580 77 258401241180837280036031487569060 79 338224665806175910403826359917160 81 279048695520503660749749744679860 83 228033691866025811588104694758310 84 56963230785491082079926972324030 85 56032243840219560659913207629740 87 162888803861941086151983446980920 88 8109295612216282777277466661020 90 3221391352171675735949347621760 89 365838336313797094670111312773720 92 71059449217793258771040861831330 94 53396351061201504780939221504460 95 298971606547965618188787755172980 96 205433728710033240536146587303480 98 60390482369643681698123236896540 99 55492722543955821182626292123200 100 159675798579961220915636577750380 101 951271973341821808246149652800 103 71496451035206324916538622002460 104 4627071446322354865658679246191 105 28646908714977345372903674056380 106 250442116395701120218855698847540 108 33395585926641690174949304619580 109 42631102138091781833497442386120 110 575409030589900600643227798799640 112 396267940588653155146652988557580 113 42382827602710664917949279748660 114 174822784878727727124389156086100 116 54992522919725411554879057206520 117 487006490528581205722651172662100 119 56006501628924819560188134584060 120 97248864760651153757755658997560 121 13521857822951923512308434980420 123 103509656751405114853432480488000 122 37468816561313586573738698790960 124 807846697125633963265908071980 125 108748851348538769079979181011420 127 293528539068779645559552849040 126 46065224327915229472928344139120 128 2298205282713155895178995716950 129 187309719428567164202866498735160 131 228677787889568878598926584972440 133 30543695833831175507281576756840 134 83503068742379489780394880846000 135 78619042028297262108564550135840 136 35732990505762768275075760957220 138 66511596731748203121102597491608 139 415240811899799745389593790277760 141 3347488340343131465643662736120 140 184157070164067589084593119788300 143 103273501840917139347405558438960 144 523471172142742974768814275492000 146 523220260015432376046470599766400 148 443710171302827937692583178658580 150 110455722058335014563671837586980 151 51682268288922115383343475684160 152 36273148499869406934947196288600 153 81594962002135158900640611840 154 84603972032622562069197101695126 155 52583419098918705280781734479600 156 140103271332061760252166800197044 158 323679047518618768191949556953251 159 2808432258472429705198245521720 160 117713168063721648419678745925730 161 171512035697792795595716813974160 163 36233935058232390970691359646320 165 1223950341555643419368529411780 167 107439338405521927318329133920 166 834550667460466819835276964391200 169 144555367671843774313804043873260 171 185324959551139170361194623987880 173 50568132545049165958489943042710 175 169949877802411824497750398049388 177 20150992102806073930273453830860 179 6812364266279328281792965759020 178 78117245830210267730393575014340 181 183708183321451714316438281091040 182 3408856950320101456283619169500 183 20559716385602519549778050174380 185 3727173245085738438096114362960 184 126843388685101682733721325442680 186 13470649015040066485080145499420 187 387631901961008938864338213480540 189 580857511513499146290106045954240 190 23805232041738476344912464348880 191 217438137526279853056085655363200 193 135310512246087216153115135481200 195 106260246082712887125346192253000 197 401638154506739276737847084725800 199 164521779834035323988050745601080 200 125391748565545075260160463483980 201 35057324530557002706337602201220 202 75655969835953765894845958596980 203 361315085513386393840210507282400 204 431009425475064802540966339571180 205 32392431492363715658328189372080 206 253918758372026243994615530656520 207 11337056983803378123469626548800 208 167566778991949625247006409230020 209 88015086772164142197527717601420 210 43625143194933742457282898245630 211 123410546396347462597584323283760 212 20743823408202197841155357274560 213 28277768002065535863095621545580 214 25852117907373087004259742953342 215 266997498326038087268912367992460 216 121086162711649705452232812359000 217 322660349697792827015738998887620 218 207940056448448404801611677822220 219 5148077049397786625570400 220 123498996323111125740763671484700 221 30906015186133241987520945271380 222 33823473358247114793357746882480 223 131437689464346379520637541397140 224 359884043647502994705180949772000 225 15807506278886356070783481617420 226 38270485033636346359654513474630 227 13903770924873911555199728298361 228 80888741754894937099318451511405 229 99594459682117830788537076874940 230 25350855052779210199434067679260 231 13081393275524722379705044159395 233 77195096180398049871034810196680 235 34094716009349018244744972171000 237 31908234753129869827033542069789 239 89062290421575173920282050791540 241 49893925338934553125938217066580 243 46800600886666196336606119616560 244 175528857953264948784942294632620 247 127867298867914014305935391743260 250 44459253181302191195686951371220 252 88998076484552733273103468099958 256 62201020650732921249572652998200 258 168240481803303330610178298316600 261 27795334170461507261967322207860 264 89605077631293754769149345233480 269 10377564443209247813701569337100 273 9884981452852230140551978376360 274 31137011549407516257633506249320 284 13638870782955032021245468606260 294 57638900316973714576859352408820 298 40058628904456220677580224362320 302 7026524039323997919462689770560 309 46207245403828819881780935322410 312 6882780979231872440050469963360 313 48914083130582883977223836590080 314 55814067216805653066058590543200 322 17825574944598882495895550073140 329 16856923688825276457739111032640 335 1312127202525517655097717442060 347 8121920126794522671795758280691 355 12084200881412999431908164512680 357 24948953339150553651250846778020 359 2041693388927269029401213621180 370 21680555035434970023327986672900 374 22669578192567374039137685856260 393 13958309618828708467949561878120 399 28198209419546396767220916438100 407 13068997163325329183328092592860 416 51662960940756053924382936456000 418 2530499996822185949096244773640 419 3473128440878577454358880670460 430 30621165602503651624793332447640 434 1716334259235129501219355296660 449 7088390551083826644851805614760 451 1953090094035975644424895796780 462 11022301536871380492081278186500 484 17387910095243772641324921280860 486 16051524399932689475931917969280 494 27086756237865800028654356072040 505 3301458551149293475650894856020 507 12044523069372511976565816988080 512 6473950261793052778228720420320 514 2210988845665314695414032756200 533 3664154750232331569701359897480 549 1908932401246834000022776890860 551 2400949242770537870633003885069 563 11160674053783088419995723175760 571 7600454396886265065802104520700 576 14378504109953023497710949320560 581 2355352510707474491690141068569 584 14604732334954517919917444410782 585 565128602315662523960082720300 591 1029615409879557325114080 593 15257322006297221250714684977240 597 15531313357667543289681019026700 598 6404010746110549364157298617660 601 2327728940690651507424519800680 602 8949433791199444731470430640609 603 8322965205009601670761837436780 610 3301463699226342873437520426420 616 18887684997867452617772004971980 618 5763325776143900304650874406310 622 1029615409879557325114080 623 24971780546087372045470707753460 647 3493194634103298508175315294949 352 3184118611899487780139708782260 672 12887579664674372613562543240780 673 5668388778531711861316449304220 467 2059230819759114650228160 679 5288332758039399049649625473480 681 7236613431059437713815580176840 705 7349579888939669798530197936820 525 32167530882686709326258329097000 710 22524953275368196130836378497260 711 3013113651333932598190033995660 713 11470685718243770162865075772020 714 11139826079014844282957927088680 715 2703079278011188526810541337500 725 9109863574157483574468513810540 726 9451383119388364663236469599420 728 20728396876084971125843164553180 738 5354658161297396097628384771000 516 2690429002194209391911755841680 743 6500666099518401736399693948040 745 21220938299297962519565088514440 750 12882731353047429870197346389440 770 6835189541929095740286248975080 774 5375756827371718405583288557220 775 11341751452968654415191716246440 776 1398557975223417264487646644820 786 2976378342394687388110783308540 798 1701948412875379221730976968660 808 1243525536798857392369673931400 821 1701948412875379221730976968660 824 3301458551149293475650894856020 829 546122695666380318771155704940 838 247165515671610254363504228000 840 1249228399370660126214852834900 517 4388926880944374721861857829400 855 4594552481146377676990140793140 857 1233852201925297792537180432820 858 25204557958731518330547313720 862 4315245080634387840913969880580 869 10763251078666559407155308800020 870 9347306365037441303101355550720 871 1476727532380348240205097158040 873 155595294894054838583789026120 878 2059230819759114650228160 351 40772770231230470074517568000 880 1028561095081073706244671311660 888 158303369268981938736289800000 889 2894833857019395089908712252220 890 6187384987205296888158680043140 288 5129363246453729558050824656060 891 3088846229638671975342240 892 1476856940146559162148123579060 379 2059230819759114650228160 894 18037185351536619281844072126020 897 4984229425675902906556094744760 899 414999113987398934303227388780 911 1619194262105407158138783549800 915 3145306063850472285552862016400 916 10754243994912322577733531899740 918 881981781916794160540941551000 919 11879068529368476917872561397080 921 2716676062791706797315994293180 925 303591263879212528980360345540 926 1528239793908103960858727097500 934 1288909270098243497863882079040 935 5148077049397786625570400 936 311892925506276297080966282140 940 80154530043713658202806013920 955 988335443832304468421115706940 429 1319305027199406660591042798280 958 808463141017198017327278871820 959 3957174901841193294879123371000 993 8771231647191387007501853234100 996 3273255193898580690680465229840 997 7562395178497746426347990006980 999 502691182351683152863375760740 1001 3832542145898317020447934298660 1005 1233851172309887912979855318740 1011 8949319941084202314173580387740 1012 6946148603154957143926689483980 1014 602131068005098034395404460000 1017 4091450982656100106837096543980 1048 2842866726784979573369925091700 1049 1426341765090706520984226906640 1070 1214094394253490925634721410100 1072 63321347707592775494515920000 1073 891417907597068487795530557040 1075 126642695415185550989031840000 1076 1037005681777179818670835641820 1077 646417800393272797538614313560 1080 1319305027199406660591042798280 1081 2088164322101715156348100156280 1083 1233851172309887912979855318740 1091 1303628761477156056537413290750 1094 1160674339299862027039627774340 432 4224092899090217867733519069880 1098 2111239446774906637867345121020 1101 4732006896055649079461459816512 1103 2024301243570332687575625748129 1104 2007448707546892215353984497640 1106 1401511233911128964738024674160 1109 838239902539796688788477622600 1114 127510022604128027492616712540 1116 743568712086458199518678138280 1117 323208900196636398769307156780 1118 84737348233087567856888784000 1121 527578640535042970787027658170 1122 1567935456769650941893035045343 562 4446391103653701640483321174340 941 376647999200205183057378136940 1124 1671142579054530455964528550360 1129 5923429341279136984679316668980 1130 2414766930173493505070454993600 1131 376647999200205183057378136940 901 239025217403539233025233672000 1137 373419033934987343836249948900 1138 33823323264320348417271302840 1143 89386524546328663206866252400 1148 300348959115344344584107990480 1152 19283457528088201440517384192000 1153 3957174901841193294879123371000 1160 424494741674431190699010993080 1161 1157526264131741089030842265660 1163 5640157697537121246768450070200 1165 646417800393272797538614313560 1166 128187118530004886976702960000 1172 676172311301151999778206829680 1178 5934792343411013802896519642200 1181 4468748559150730550247959669640 1182 379337101393389794947348282720 914 53437039772749025173420752000 1183 15745908463288070172969625440 1184 639603661940063194263165062780 1187 213687384279985754969662224600 1188 273991351370322038966334049460 1189 496342015301223695958206372400 1192 121037234517268598007110276760 1193 80154530043713658202806013920 1196 1207133682038923279950470056820 1199 162231814795307343958687412400 1200 434642807634754221312243330380 1201 514807704939778662557040000000000000000 1202 514807704939778662557040000000000000000 1203 514807704939778662557040000000000000000 1204 514807704939778662557040000000000000000 1205 514807704939778662557040000000000000000 1206 514807704939778662557040000000000000000 1207 514807704939778662557040000000000000000 1208 514807704939778662557040000000000000000 1209 514807704939778662557040000000000000000 1211 514807704939778662557040000000000000000 1212 514807704939778662557040000000000000000 1213 514807704939778662557040000000000000000 1214 514807704939778662557040000000000000000 1215 514807704939778662557040000000000000000 1216 514807704939778662557040000000000000000 1217 514807704939778662557040000000000000000 1218 514807704939778662557040000000000000000 1219 514807704939778662557040000000000000000 1220 514807704939778662557040000000000000000 1221 514807704939778662557040000000000000000 1222 514807704939778662557040000000000000000 1223 514807704939778662557040000000000000000 1224 514807704939778662557040000000000000000 1225 514807704939778662557040000000000000000 1226 514807704939778662557040000000000000000 1227 514807704939778662557040000000000000000 1228 514807704939778662557040000000000000000 1230 514807704939778662557040000000000000000 1231 514807704939778662557040000000000000000 1234 514807704939778662557040000000000000000 1235 514807704939778662557040000000000000000 1236 514807704939778662557040000000000000000 1237 514807704939778662557040000000000000000 1238 514807704939778662557040000000000000000 1239 514807704939778662557040000000000000000 1240 514807704939778662557040000000000000000 1241 514807704939778662557040000000000000000 1242 514807704939778662557040000000000000000 1243 514807704939778662557040000000000000000 1244 514807704939778662557040000000000000000 1245 514807704939778662557040000000000000000 1246 514807704939778662557040000000000000000 1247 514807704939778662557040000000000000000 1248 514807704939778662557040000000000000000 1249 514807704939778662557040000000000000000 1250 514807704939778662557040000000000000000 1251 514807704939778662557040000000000000000 1252 514807704939778662557040000000000000000 1253 514807704939778662557040000000000000000 1254 514807704939778662557040000000000000000 1255 514807704939778662557040000000000000000 1256 514807704939778662557040000000000000000 1257 514807704939778662557040000000000000000 1258 514807704939778662557040000000000000000 1259 514807704939778662557040000000000000000 1260 514807704939778662557040000000000000000 1261 514807704939778662557040000000000000000 1262 514807704939778662557040000000000000000 1263 514807704939778662557040000000000000000 1264 514807704939778662557040000000000000000 1265 514807704939778662557040000000000000000 1267 514807704939778662557040000000000000000 1268 514807704939778662557040000000000000000 1270 514807704939778662557040000000000000000 1271 514807704939778662557040000000000000000 1272 514807704939778662557040000000000000000 1273 514807704939778662557040000000000000000 1274 514807704939778662557040000000000000000 1275 514807704939778662557040000000000000000 1276 514807704939778662557040000000000000000 1277 514807704939778662557040000000000000000 1279 514807704939778662557040000000000000000 1280 514807704939778662557040000000000000000 1281 514807704939778662557040000000000000000 1282 514807704939778662557040000000000000000 1283 514807704939778662557040000000000000000 1284 514807704939778662557040000000000000000 1285 514807704939778662557040000000000000000 1286 514807704939778662557040000000000000000 1287 514807704939778662557040000000000000000 1288 514807704939778662557040000000000000000 1289 514807704939778662557040000000000000000 1290 514807704939778662557040000000000000000 1291 514807704939778662557040000000000000000 1292 514807704939778662557040000000000000000 1293 514807704939778662557040000000000000000 1294 514807704939778662557040000000000000000 1296 514807704939778662557040000000000000000 1298 514807704939778662557040000000000000000 1299 514807704939778662557040000000000000000 1300 514807704939778662557040000000000000000 1301 514807704939778662557040000000000000000 1302 514807704939778662557040000000000000000 1304 514807704939778662557040000000000000000 1305 514807704939778662557040000000000000000 1306 514807704939778662557040000000000000000 1307 514807704939778662557040000000000000000 1308 514807704939778662557040000000000000000 1309 514807704939778662557040000000000000000 1310 514807704939778662557040000000000000000 1312 514807704939778662557040000000000000000 1313 514807704939778662557040000000000000000 1314 514807704939778662557040000000000000000 1315 514807704939778662557040000000000000000 1316 514807704939778662557040000000000000000 1317 514807704939778662557040000000000000000 1318 514807704939778662557040000000000000000 1320 514807704939778662557040000000000000000 1321 514807704939778662557040000000000000000 1322 514807704939778662557040000000000000000 1323 514807704939778662557040000000000000000 1324 514807704939778662557040000000000000000 1325 514807704939778662557040000000000000000 1326 514807704939778662557040000000000000000 1327 514807704939778662557040000000000000000 1328 514807704939778662557040000000000000000 1329"

def total := combine bodyText finalWeights
theorem verifiedSteps : total.b = 242318247348985229139957998079684000 ∧
    checked 1029615409879557325114080 235348310665 total := by native_decide

theorem lower (x : Val) (hx : Feasible x) : (235348310665 : ℝ) ≤ 5000 * objective x := by
  exact bound hx verifiedSteps.2

end German

/- Check the detailed residual table using only the generated, unaltered values. -/
namespace Residuals
abbrev Entry := String × String × ℚ × ℚ
def record (k name : String) (q d : ℚ) : List Entry :=
  if 0 < d then [(k,name,q,d)] else []
def row (r : Row) : List Entry :=
  let q := qlinear originalQ r.coefficients
  let b := qscalar r.rhs
  match r.sense, r.signedRange with
  | .eq, none => record "row" r.name q |q-b|
  | .le, none => record "row" r.name q (q-b)
  | _, _ => [("unexpected",r.name,0,0)]
def col (v : Variable) : List Entry :=
  let q := originalQ v.name
  let lo := v.lower.toList.flatMap (fun b => record "bound" v.name q (qscalar b-q))
  let hi := v.upper.toList.flatMap (fun b => record "bound" v.name q (q-qscalar b))
  lo ++ hi ++ (match v.domain with
    | .integer => record "integrality" v.name q |q-(nearestInteger q : ℚ)|
    | .continuous => [])
def actual : List Entry := model.rows.flatMap row ++ model.variables.flatMap col
def expected : List Entry := [
  ("row", "R0000001", (63050265934093115217 / 31250000000000000000000000000), (63050265934093115217 / 31250000000000000000000000000)),
  ("row", "R0000123", (-44475895369 / 250000000000000000000000000), (44475895369 / 250000000000000000000000000)),
  ("row", "R0000126", (-44475895369 / 250000000000000000000000000), (44475895369 / 250000000000000000000000000)),
  ("row", "R0000128", (-1779035814761 / 10000000000000000000000000000), (1779035814761 / 10000000000000000000000000000)),
  ("row", "R0000129", (-1779035814761 / 10000000000000000000000000000), (1779035814761 / 10000000000000000000000000000)),
  ("row", "R0000131", (-1779035814761 / 10000000000000000000000000000), (1779035814761 / 10000000000000000000000000000)),
  ("row", "R0000132", (-83558071629521 / 10000000000000000000000000000), (83558071629521 / 10000000000000000000000000000)),
  ("row", "R0000134", (1021339847973 / 200000000000000000000000000), (1021339847973 / 200000000000000000000000000)),
  ("row", "R0000188", (51066992398649 / 10000000000000000000000000000), (51066992398649 / 10000000000000000000000000000)),
  ("row", "R0000189", (-1 / 2500000000000000000000000000), (1 / 2500000000000000000000000000)),
  ("row", "R0000190", (-5710970690599 / 5000000000000000000000000000), (5710970690599 / 5000000000000000000000000000)),
  ("row", "R0000235", (-2321989145973 / 2500000000000000000000000000), (2321989145973 / 2500000000000000000000000000)),
  ("row", "R0000236", (19 / 5000000000000000), (19 / 5000000000000000)),
  ("row", "R0005705", (263955524104631 / 250000000000000000000000000), (263955524104631 / 250000000000000000000000000)),
  ("row", "R0006963", (3648933007601347 / 5000000000000000000000000000), (3648933007601347 / 5000000000000000000000000000)),
  ("row", "R0009636", (3648933007601347 / 10000000000000000000000000000), (3648933007601347 / 10000000000000000000000000000)),
  ("row", "R0010767", (1727321989145973 / 2500000000000000000000000000), (1727321989145973 / 2500000000000000000000000000)),
  ("bound", "C0000133", (8499999999999963 / 100000000000000), (37 / 100000000000000)),
  ("bound", "C0000234", (3799999999999931 / 100000000000000), (69 / 100000000000000)),
  ("bound", "C0000235", (1499999999999909 / 100000000000000), (91 / 100000000000000)),
  ("integrality", "C0005739", (263955524104631 / 250000000000000000000000000), (263955524104631 / 250000000000000000000000000)),
  ("integrality", "C0005828", (156249999999967 / 31250000000000), (33 / 31250000000000)),
  ("bound", "C0006641", (-1420715397178659 / 1000000000000000000000000000), (1420715397178659 / 1000000000000000000000000000)),
  ("integrality", "C0006641", (-1420715397178659 / 1000000000000000000000000000), (1420715397178659 / 1000000000000000000000000000)),
  ("integrality", "C0006997", (3648933007601347 / 5000000000000000000000000000), (3648933007601347 / 5000000000000000000000000000)),
  ("bound", "C0007035", (-1727321989145973 / 2500000000000000000000000000), (1727321989145973 / 2500000000000000000000000000)),
  ("integrality", "C0007035", (-1727321989145973 / 2500000000000000000000000000), (1727321989145973 / 2500000000000000000000000000)),
  ("integrality", "C0009670", (3648933007601347 / 10000000000000000000000000000), (3648933007601347 / 10000000000000000000000000000)),
  ("integrality", "C0010778", (4999999999995469 / 5000000000000000), (4531 / 5000000000000000)),
  ("integrality", "C0010801", (1727321989145973 / 2500000000000000000000000000), (1727321989145973 / 2500000000000000000000000000))]
def countKind (k : String) := (actual.filter fun t => t.1 == k).length

def marked (v : Variable) : Bool :=
  match v.domain with
  | .integer => true
  | .continuous => false

theorem dimensions :
    model.variables.length = 10813 ∧ (model.variables.filter marked).length = 10574 ∧
    model.rows.length = 10779 ∧ (model.rows.map (fun r => r.coefficients.length)).sum = 175547 ∧
    model.objName = "R0010780" ∧
    (model.rows.all fun r => r.signedRange.isNone) = true ∧
    (German.J.map fun j => German.width j + 1).sum = 36782 := by
  native_decide

theorem detailed :
    actual = expected ∧ countKind "row" = 17 ∧ countKind "bound" = 5 ∧
    countKind "integrality" = 8 ∧
    (actual.map (fun t => t.2.2.2)).foldl max 0 =
      63050265934093115217 / 31250000000000000000000000000 ∧
    (63050265934093115217 / 31250000000000000000000000000 : ℚ) < tolerance ∧
    (model.variables.map Variable.name).length = 10813 ∧
    Source.parseSolution Source.supplied (model.variables.map Variable.name) false =
      some (some (4709586964939999,100000000),Source.nonzero) ∧
    Source.nonzero.length = 487 ∧
    qscalar (4709586964939999,100000000) = candidateValue := by
  native_decide
end Residuals

#print axioms German.lower
#print axioms Residuals.detailed

theorem detailedComparison :
    dual = (47069662133 / 1000) ∧ candidateValue > dual ∧ dual > 0 ∧
    candidateValue - dual = (2620751639999 / 100000000) ∧
    (candidateValue - dual)/dual = (2620751639999 / 4706966213300000) ∧
    (candidateValue - dual)/dual * 100 = (2620751639999 / 47069662133000) ∧
    (1/10000 : ℚ) < (candidateValue - dual)/dual ∧
    556781 / 10000000 ≤ (candidateValue - dual)/dual * 100 ∧
    (candidateValue - dual)/dual * 100 < 556782 / 10000000 ∧
    candidateValue / (1 + 1/10000) = (4709586964939999 / 100010000) ∧
    dual < candidateValue / (1 + 1/10000) := by
  native_decide
#print axioms detailedComparison

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x hx
  have h := German.lower x hx
  norm_num [dual]
  linarith only [h]
