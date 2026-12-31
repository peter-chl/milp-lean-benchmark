import Statement
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Positivity.Basic

open Portable MilpGoal.Statement

namespace R4

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

-- Additional checks on the *supplied* vector, independent of the dual argument.
deriving instance DecidableEq for Domain, Sense, Variable, Row
def bad := model.rows.filter (fun r => decide (¬ rowCheck originalQ 0 r))
def peak : ℚ := 3 / 312500000000000

theorem diagnostics :
    Source.parseSolution Source.supplied (model.variables.map Variable.name) false =
      some (some (-6020203,1), Source.nonzero) ∧
    model.variables.length = 6839 ∧ model.rows.length = 10883 ∧
    (model.variables.filter fun v => match v.domain with
       | .integer => true | .continuous => false).length = 6208 ∧
    (model.rows.filter (fun r => decide (r.sense = .eq))).length = 2831 ∧
    (model.rows.filter (fun r => decide (r.sense = .le))).length = 4224 ∧
    (model.rows.filter (fun r => decide (r.sense = .ge))).length = 3828 ∧
    (∀ r ∈ model.rows, r.signedRange = none) ∧
    (model.rows.map (fun r => r.coefficients.length)).sum = 27383 ∧
    (∀ v ∈ model.variables, variableCheck originalQ 0 v) ∧
    bad.length = 78 ∧ Within originalQ peak ∧
    (∃ r ∈ bad, r.name = "Dynamics_82_t_r" ∧ r.sense = .le ∧
      r.signedRange = none ∧ qlinear originalQ r.coefficients - qscalar r.rhs = peak) ∧
    ([-6020203, 3, 200, 20000, 6000000] : List ℚ) =
      qobjective originalQ :: (["n_votes#1","n_votes#2","n_votes#3","n_votes#4"].map originalQ) := by
  native_decide

-- Index into the actual decoded rows and columns. Retain the original string names.
def rows := model.rows.toArray
def cols := model.variables.toArray
def rr (k : Nat) := rows[k]?.getD ⟨"",.eq,(0,1),none,[]⟩
def vn (k : Nat) := (cols[k]?.map Variable.name).getD ""


def R (k : Nat) (s : Sense) (b : Scalar) (a : Terms) : Prop :=
  rows[k]? = some (rr k) ∧ (rr k).sense = s ∧ (rr k).rhs = b ∧
    (rr k).signedRange = none ∧ (rr k).coefficients.Perm a

instance (k s b a) : Decidable (R k s b a) := by unfold R; infer_instance

def V (k : Nat) (v : String) (d : Domain := .integer) (u : Nat := 1) : Prop :=
  cols[k]? = some ⟨v,d,some (0,1),some (u,1)⟩

instance (k v d u) : Decidable (V k v d u) := by unfold V; infer_instance

variable {z : Val}

theorem R.use {k s b a} (h : R k s b a) (hz : Feasible z) :
    rowOK z ⟨(rr k).name,s,b,none,a⟩ := by
  obtain ⟨he,hs,hb,hn,ha⟩ := h
  have hm : rr k ∈ model.rows := List.mem_of_getElem? (by
    rw [← List.getElem?_toArray]; exact he)
  have h0 := hz.2 _ hm
  have hl : linear z (rr k).coefficients = linear z a :=
    (ha.map (fun t : String × Scalar => scalar t.2 * z t.1)).sum_eq
  unfold rowOK at *
  rw [hl, hs, hb, hn] at h0
  exact h0

theorem V.use {k v d u} (h : V k v d u) (hz : Feasible z) :
    variableOK z ⟨v,d,some (0,1),some (u,1)⟩ := by
  apply hz.1
  apply List.mem_of_getElem? (i := k)
  rw [← List.getElem?_toArray]
  exact h

theorem V.bit {k v} (h : V k v) (hz : Feasible z) : z v = 0 ∨ z v = 1 := by
  obtain ⟨hi,hl,hu⟩ := h.use hz
  change ∃ n : ℤ, z v = n at hi
  obtain ⟨n,en⟩ := hi
  have l : (0:ℝ) ≤ z v := by simpa [scalar] using hl (0,1) rfl
  have u : z v ≤ (1:ℝ) := by simpa [scalar] using hu (1,1) rfl
  rw [en] at l u ⊢
  norm_cast at l u ⊢
  omega

abbrev I := Fin 11
abbrev T := Fin 4
def ids : List I := List.finRange 11
def y (i : I) (t : Nat) := s!"y#{i.val}#{t}"
def x (t : Nat) := s!"x#{t}"
def p (i j : I) (t : Nat) := s!"v_pull#{i.val}#{j.val}#{t}"
def c (i : I) (t : Nat) := s!"c_pull#{i.val}#{t}"
def vc (i j : I) (t : Nat) := s!"v_cont#{i.val}#{j.val}#{t}"
def cc (i : I) (t : Nat) := s!"c_cont#{i.val}#{t}"
def n (i : I) (t : Nat) := s!"n_conf#{i.val}#{t}"
def sm (i : I) (t : Nat) := s!"sum_conf#{i.val}#{t}"
def b (i : I) (t : Nat) := s!"is_voter#{i.val}#{t+1}"
def nv (t : Nat) := s!"n_votes#{t+1}"

def one : Scalar := (1,1)
def neg : Scalar := (-1,1)
def zero : Scalar := (0,1)

-- Row and column schedules. Indices are zero-based in the MPS order.
def block (t : Nat) (i : I) := 11*t+i.val
def tri (t : Nat) (i j : I) := 55*t + i.val*(21-i.val)/2 + j.val - i.val - 1

def initial (i : I) : Scalar := (rr (4+i.val)).rhs

theorem starts : ∀ i : I, R (4+i.val) .eq (initial i) [(y i 0,one)] ∧
    0 < (initial i).2 ∧ 10*(initial i).1 = (i.val : ℤ)*(initial i).2 := by
  native_decide

theorem pairs : ∀ (t : T) (i j : I), i < j →
    V (239+tri t i j) (p i j t) ∧
    R (499+tri t i j) .le one [(y i t,neg),(y j t,one),(p i j t,(17,20))] ∧
    R (719+tri t i j) .ge (150001,1000000)
      [(y i t,neg),(y j t,one),(p i j t,(150001,1000000))] ∧
    R (939+110*t.val+10*i.val+j.val-1) .eq zero [(p i j t,one),(p j i t,neg)] := by
  native_decide

theorem refls : ∀ (t : T) (i : I),
    R (1379+block t i) .eq one [(p i i t,one)] := by native_decide

def left (i : I) (t : Nat) := s!"c_left#{i.val}#{t}"
def right (i : I) (t : Nat) := s!"c_right#{i.val}#{t}"

theorem switches : ∀ (t : T) (i : I),
    V (195+block t i) (c i t) ∧ V (103+2*block t i) (left i t) ∧
    R (103+block t i) .eq one [(left i t,one),(right i t,one)] ∧
    R (323+block t i) .ge neg [(y i t,one),(x t,neg),(c i t,(-17,20))] ∧
    R (367+block t i) .ge neg [(y i t,neg),(x t,one),(c i t,(-17,20))] ∧
    R (411+block t i) .ge zero [(y i t,neg),(left i t,one),(right i t,(-150001,1000000)),
      (x t,one),(c i t,(150001,1000000))] ∧
    R (455+block t i) .ge zero [(y i t,one),(left i t,(-150001,1000000)),(right i t,one),
      (x t,neg),(c i t,(150001,1000000))] := by native_decide

abbrev ProductRows (r v : Nat) (a u w : String) :=
  V (v+1) (vn (v+1)) .integer 0 ∧ V (v+2) (vn (v+2)) ∧ V (v+5) w .continuous ∧
  R r .eq one [(a,one),(vn v,one),(vn (v+1),neg)] ∧
  R (r+1) .le zero [(vn (v+1),neg),(vn (v+2),one)] ∧
  R (r+2) .le zero [(vn v,neg),(vn (v+3),one)] ∧
  R (r+4) .ge zero [(vn v,neg),(vn (v+3),one)] ∧
  R (r+5) .eq one [(vn (v+2),one),(vn (v+3),one),(vn (v+4),one)] ∧
  R (r+6) .le one [(u,neg),(vn (v+4),one),(w,one)] ∧
  R (r+7) .ge neg [(u,neg),(vn (v+4),neg),(w,one)] ∧
  R (r+8) .le zero [(vn (v+4),neg),(w,one)]

theorem prodC : ∀ (t : T) (i : I),
    ProductRows (1467+9*block t i) (767+6*block t i) (c i t) (x t) (cc i t) := by
  native_decide

def triple (t : Nat) (i j : I) := 121*t + 11*i.val + j.val

theorem prodV : ∀ (t : T) (i j : I),
    ProductRows (1863+9*triple t i j) (1031+6*triple t i j) (p i j t) (y i t) (vc i j t) := by
  native_decide

def minusList (f : I → String) := ids.map fun j => (f j,neg)

theorem sums : ∀ (t : T) (i : I),
    V (723+block t i) (n i t) .integer 12 ∧
    R (1423+block t i) .eq zero
      ((n i t,one)::(c i t,neg)::minusList (fun j => p j i t)) ∧
    R (6219+block t i) .eq zero
      ((sm i t,one)::(cc i t,neg)::minusList (fun j => vc j i t)) := by native_decide

abbrev DynRows (r v k : Nat) (a u w : String) :=
  V (v+2) (vn (v+2)) ∧ V (v+3) (vn (v+3)) ∧ V (v+4) (vn (v+4)) ∧
  R r .eq (k,1) [(a,one),(vn v,one),(vn (v+1),neg)] ∧
  R (r+1) .le zero [(vn (v+1),neg),(vn (v+2),one)] ∧
  R (r+2) .le zero [(vn v,neg),(vn (v+3),one)] ∧
  R (r+3) .ge zero ((vn (v+1),neg)::(if k=12 then [] else [(vn (v+2),(12-(k:ℤ),1))])) ∧
  R (r+4) .ge zero [(vn v,neg),(vn (v+3),(k,1))] ∧
  R (r+5) .eq one [(vn (v+2),one),(vn (v+3),one),(vn (v+4),one)] ∧
  R (r+6) .le (k,1) [(w,(k,1)),(u,neg),(vn (v+4),(k,1))] ∧
  R (r+7) .ge (-12,1) [(w,(k,1)),(u,neg),(vn (v+4),(-12,1))]

theorem dynamics : ∀ (t : T) (i : I) (j : Fin 12),
    DynRows (6270+103*block t i+8*j.val) (3984+65*block t i+5*j.val) (j.val+1)
      (n i t) (sm i t) (y i (t.val+1)) := by native_decide

theorem scores : ∀ (t : T) (i : I),
    V (4+11*t.val+(10-i.val)) (b i t) ∧
    R (10795+block t i) .le (3,2) [(b i t,(875001,1000000)),(y i (t.val+1),one)] ∧
    R (10839+block t i) .le (1,2) [(b i t,(875001,1000000)),(y i (t.val+1),neg)] := by
  native_decide

theorem weights : ∀ t : T, R t.val .eq zero ((nv t,one) ::
    ids.map fun i => (b i t, (-(100^(t.val) : ℤ),1))) := by native_decide

theorem boxX : ∀ t : T, V (191+t.val) (x t) .continuous := by native_decide

-- Consequences over arbitrary exact real assignments.
theorem product {r v a u w} (h : ProductRows r v a u w) (hz : Feasible z)
    (ha : z a = 0 ∨ z a = 1) : z w = z a * z u := by
  obtain ⟨va,vb,vw,h0,h1,h2,h4,h5,h6,h7,h8⟩ := h
  have l := (va.use hz).2.1 (0,1) rfl
  have g := (va.use hz).2.2 (0,1) rfl
  have lb := (vb.use hz).2.1 (0,1) rfl
  have lw := (vw.use hz).2.1 (0,1) rfl
  have e := h0.use hz
  have e1 := h1.use hz
  have e2 := h2.use hz
  have e4 := h4.use hz
  have e5 := h5.use hz
  have e6 := h6.use hz
  have e7 := h7.use hz
  have e8 := h8.use hz
  norm_num [rowOK,linear,scalar,one,neg,zero] at l g lb lw e e1 e2 e4 e5 e6 e7 e8
  have eq : z (vn (v+4)) = z a := by linarith only [l,g,lb,e,e1,e2,e4,e5]
  rcases ha with h | h <;> rw [h] <;> linarith only [eq,h,lw,e6,e7,e8]

theorem dyn {r v k a u w} (h : DynRows r v k a u w) (hz : Feasible z)
    (ha : z a = (k : ℝ)) : (k : ℝ)*z w = z u := by
  obtain ⟨va,vb,vf,h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have e := h0.use hz
  have e1 := h1.use hz
  have e2 := h2.use hz
  have e3 := h3.use hz
  have e4 := h4.use hz
  have e5 := h5.use hz
  have e6 := h6.use hz
  have e7 := h7.use hz
  have ea := va.bit hz
  have eb := vb.bit hz
  norm_num [rowOK,linear,scalar,one,neg,zero] at e e1 e2 e4 e5 e6 e7
  have ef : z (vn (v+4)) = 1 := by
    by_cases hk : k = 12
    · simp [hk,rowOK,linear,scalar,one,neg,zero] at e3
      rcases ea with ea|ea <;> rcases eb with eb|eb <;> linarith only [ea,eb,e1,e2,e3,e4,e5,ha,e]
    · norm_num [hk,rowOK,linear,scalar,one,neg,zero] at e3
      rcases ea with ea|ea <;> rcases eb with eb|eb
      · linarith only [e5,ea,eb]
      · rw [ea] at e3
        linarith only [ha,e,eb,e2,e3]
      · rw [eb] at e4
        linarith only [ha,e,ea,e1,e4]
      · have l := (show 0 ≤ z (vn (v+4)) by
          rcases vf.bit hz with h|h <;> linarith)
        linarith only [l,e5,ea,eb]
  rw [ef] at e6 e7
  linarith only [e6,e7]

def Relation (d a : ℝ) : Prop :=
  (a = 1 ∧ 1000000*d ≤ 150000) ∨ (a = 0 ∧ 150001 ≤ 1000000*d)

theorem pairRule (hz : Feasible z) (t : T) (i j : I) (ij : i < j) :
    z (p i j t) = z (p j i t) ∧ Relation (z (y j t) - z (y i t)) (z (p i j t)) := by
  obtain ⟨v,r,s,g⟩ := pairs t i j ij
  have l := r.use hz
  have u := s.use hz
  have e := g.use hz
  norm_num [rowOK,linear,scalar,one,neg,zero] at l u e
  refine ⟨by linarith only [e], ?_⟩
  rcases v.bit hz with h|h
  · exact Or.inr ⟨h,by linarith only [h,u]⟩
  · exact Or.inl ⟨h,by linarith only [h,l]⟩

theorem ruleV (hz : Feasible z) (t : T) (j i : I) :
    Relation (if j < i then z (y i t)-z (y j t) else z (y j t)-z (y i t)) (z (p j i t)) := by
  by_cases h : j < i
  · rw [if_pos h]
    exact (pairRule hz t j i h).2
  · rw [if_neg h]
    rcases Fin.lt_or_eq_of_le (Fin.not_lt.mp h) with lt|eq
    · rw [← (pairRule hz t i j lt).1]
      exact (pairRule hz t i j lt).2
    · subst j
      have e := (refls t i).use hz
      norm_num [rowOK,linear,scalar,one] at e
      exact Or.inl ⟨e,by norm_num⟩

theorem ruleC (hz : Feasible z) (t : T) (i : I) :
    (z (c i t) = 1 ∧ 1000000*(z (x t)-z (y i t)) ≤ 150000 ∧
        1000000*(z (y i t)-z (x t)) ≤ 150000) ∨
    (z (c i t) = 0 ∧ (150001 ≤ 1000000*(z (x t)-z (y i t)) ∨
        150001 ≤ 1000000*(z (y i t)-z (x t)))) := by
  obtain ⟨v,w,r,s,g,o,f⟩ := switches t i
  have e := r.use hz
  have l := s.use hz
  have u := g.use hz
  have m := o.use hz
  have k := f.use hz
  norm_num [rowOK,linear,scalar,one,neg,zero] at e l u m k
  rcases v.bit hz with h|h
  · refine Or.inr ⟨h,?_⟩
    rcases w.bit hz with d|d
    · exact Or.inl (by linarith only [h,d,m,e])
    · exact Or.inr (by linarith only [h,d,k,e])
  · exact Or.inl ⟨h, by linarith only [l,h], by linarith only [u,h]⟩

-- Eliminating a product uses only the original rows, with no discretization of x or y.
theorem sumNeg (z : Val) (f : I → String) :
    linear z (minusList f) = - (ids.map fun j => z (f j)).sum := by
  simp [linear,minusList,List.map_map,Function.comp_def,neg,scalar,List.sum_neg]

theorem totals (hz : Feasible z) (t : T) (i : I) :
    z (n i t) = z (c i t) + (ids.map fun j => z (p j i t)).sum ∧
    z (sm i t) = z (c i t)*z (x t) + (ids.map fun j => z (p j i t)*z (y j t)).sum := by
  obtain ⟨_,a,d⟩ := sums t i
  have e := a.use hz
  have f := d.use hz
  have l (u v : String) (g : I → String) :
      linear z ((u,one)::(v,neg)::minusList g) = z u - z v - (ids.map fun j => z (g j)).sum := by
    rw [← neg_neg (ids.map fun j => z (g j)).sum, ← sumNeg]
    simp [linear,one,neg,scalar,sub_eq_add_neg,add_assoc]
  simp only [rowOK,l] at e f
  have ec := product (prodC t i) hz ((switches t i).1.bit hz)
  have ev (j : I) : z (vc j i t) = z (p j i t)*z (y j t) := by
    apply product (prodV t j i) hz
    rcases ruleV hz t j i with g|g
    · exact Or.inr g.1
    · exact Or.inl g.1
  simp only [ec,ev] at f
  norm_num [scalar,zero] at e f
  constructor <;> linarith

-- Affine expressions, in the order 1, x#0, x#1, x#2, x#3.
structure L where
  e : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace L

def num (k : ℤ) : L := ⟨k,0,0,0,0⟩
def plus (f g : L) : L := ⟨f.e+g.e,f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d⟩
def sub (f g : L) : L := ⟨f.e-g.e,f.a-g.a,f.b-g.b,f.c-g.c,f.d-g.d⟩
def mul (f : L) (k : ℤ) : L := ⟨k*f.e,k*f.a,k*f.b,k*f.c,k*f.d⟩
def inc (f : L) (k : ℤ) : L := {f with e := f.e+k}
def rev (f : L) (k : ℤ) : L := ⟨k-f.e,-f.a,-f.b,-f.c,-f.d⟩
def pivot (f : L) : Nat × ℤ :=
  if f.d != 0 then (4,f.d) else if f.c != 0 then (3,f.c) else
  if f.b != 0 then (2,f.b) else if f.a != 0 then (1,f.a) else (0,0)

noncomputable def eval (z : Val) (f : L) : ℝ :=
  f.e + f.a*z (x 0) + f.b*z (x 1) + f.c*z (x 2) + f.d*z (x 3)

@[simp] theorem ev_num (z : Val) (k : ℤ) : eval z (num k) = k := by simp [eval,num]
@[simp] theorem ev_plus (z : Val) (f g : L) :
    eval z (f.plus g) = eval z f + eval z g := by simp [eval,plus]; ring
@[simp] theorem ev_sub (z : Val) (f g : L) :
    eval z (f.sub g) = eval z f - eval z g := by simp [eval,sub]; ring
@[simp] theorem ev_mul (z : Val) (f : L) (k : ℤ) :
    eval z (f.mul k) = k * eval z f := by simp [eval,mul]; ring
@[simp] theorem ev_inc (z : Val) (f : L) (k : ℤ) :
    eval z (f.inc k) = eval z f + k := by simp [eval,inc]; ring
@[simp] theorem ev_rev (z : Val) (f : L) (k : ℤ) :
    eval z (f.rev k) = k - eval z f := by simp [eval,rev]; ring

theorem constant (z : Val) (f : L) (h : f.pivot.1 = 0) : eval z f = f.e := by
  unfold pivot at h
  split at h <;> simp_all [eval]
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all

end L

-- Each constraint f means eval z f ≥ 0. The pivot is cached only for speed.
abbrev Face := (Nat × ℤ) × L
abbrev P := List Face
def Valid (z : Val) (q : P) := ∀ g ∈ q, 0 ≤ L.eval z g.2
def cancel (f g : L) (a b : ℤ) : L := (f.mul |b|).plus (g.mul |a|)

-- A false answer is a contradiction. At exhaustion the test conservatively accepts.
def possible (q : P) : Nat → L → Bool
  | 0, _ => true
  | n+1, f =>
    let u := f.pivot
    if u.1 = 0 then decide (0 ≤ f.e)
    else q.all fun g =>
      if u.1 = g.1.1 ∧ u.2*g.1.2 < 0 then
        possible q n (cancel f g.2 u.2 g.1.2)
      else true

def can (q : P) (f : L) := possible q 5 f

theorem possible_ok {q : P} (hq : Valid z q) (d : Nat) (f : L) (hf : 0 ≤ L.eval z f) :
    possible q d f = true := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [possible]
    split
    next h =>
      rw [L.constant z f h] at hf
      simp [show 0 ≤ f.e by exact_mod_cast hf]
    next =>
      apply List.all_eq_true.mpr
      intro g hg
      dsimp only
      split
      · apply ih
        rw [cancel,L.ev_plus,L.ev_mul,L.ev_mul]
        exact add_nonneg (mul_nonneg (by positivity) hf) (mul_nonneg (by positivity) (hq g hg))
      · rfl

-- Forgetting constraints at any point is safe. This filter keeps lists small.
def keep (q : P) (f : L) (g : Face) : Bool :=
  let u := f.pivot
  if u.1 = g.1.1 ∧ u.2*g.1.2 > 0 then
    can q ((f.mul |g.1.2|).sub (g.2.mul |u.2|))
  else true

def cut (q : P) (f : L) : List P :=
  if can q f then
    if f.pivot.1 = 0 ∨ can q (f.rev 0) = false ∨ (f.pivot,f) ∈ q then [q]
    else [(f.pivot,f)::q.filter (keep q f)]
  else []

theorem cut_ok {q : P} (hq : Valid z q) (f : L) (hf : 0 ≤ L.eval z f) :
    ∃ r ∈ cut q f, Valid z r := by
  have e : can q f = true := possible_ok hq 5 f hf
  unfold cut
  rw [if_pos e]
  split
  · exact ⟨_,List.mem_singleton_self _,hq⟩
  · refine ⟨_,List.mem_singleton_self _,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with eq|h
    · subst g; exact hf
    · exact hq _ (List.mem_filter.mp h).1

-- All affine values at layer t are in units 1 / (1000000 * sc t).
def sc (t : Nat) : ℤ := 27720^t
def axis (t : T) : L :=
  match t.val with
  | 0 => ⟨0,1,0,0,0⟩
  | 1 => ⟨0,0,1,0,0⟩
  | 2 => ⟨0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,1⟩
def input (t : T) := (axis t).mul (1000000 * sc t)
def face (f : L) : Face := (f.pivot,f)
def box : P := (List.finRange 4).flatMap fun t => [face (axis t),face ((axis t).rev 1)]
abbrev Y := I → L
def seed : Y := fun i => L.num (100000*i.val)

structure Acc where
  q : P
  w : L
  k : Nat

def delta (f : Y) (i j : I) : L :=
  if j < i then (f i).sub (f j) else (f j).sub (f i)

def addV (t : T) (f : Y) (i j : I) (a : Acc) : List Acc :=
  let d := delta f i j
  ((cut a.q (d.rev (150000 * sc t))).map fun q => ⟨q,a.w.plus (f j),a.k+1⟩) ++
  ((cut a.q (d.inc (-150001 * sc t))).map fun q => ⟨q,a.w,a.k⟩)

def gather (t : T) (f : Y) (q : P) (i : I) : List I → List Acc
  | [] => [⟨q,L.num 0,0⟩]
  | j::js => (gather t f q i js).flatMap (addV t f i j)

def addC (t : T) (f : Y) (i : I) (a : Acc) : List Acc :=
  let d := (input t).sub (f i)
  let off := cut a.q (d.inc (-150001 * sc t)) ++ cut a.q (d.rev (-150001 * sc t))
  let on := (cut a.q (d.inc (150000 * sc t))).flatMap fun q => cut q (d.rev (150000 * sc t))
  (off.map fun q => ⟨q,a.w,a.k⟩) ++ (on.map fun q => ⟨q,a.w.plus (input t),a.k+1⟩)

def choices (t : T) (f : Y) (q : P) (i : I) :=
  (gather t f q i ids).flatMap (addC t f i)

def mean (a : Acc) := a.w.mul ((27720 / a.k : Nat) : ℤ)
abbrev Node := P × Y
def build (t : T) (f : Y) (q : P) : List I → List Node
  | [] => [(q,seed)]
  | i::is => (build t f q is).flatMap fun r =>
      (choices t f r.1 i).map fun a =>
        (a.q, fun j => if j = i then mean a else r.2 j)

def step (t : T) (r : Node) := build t r.2 r.1 ids.reverse

def hit (q : P) (v : L) (t : Nat) : Bool :=
  can q (v.inc (-375001 * sc t)) && can q (v.rev (624999 * sc t))

def cnt (g : I → Bool) : Nat := (ids.map fun i => (g i).toNat).sum
def last (r : Node) (i : I) : Bool :=
  (choices 3 r.2 r.1 i).any fun a => hit a.q (mean a) 4
def bound (r s u : Node) : Nat :=
  cnt (fun i => hit u.1 (r.2 i) 1) +
  100 * cnt (fun i => hit u.1 (s.2 i) 2) +
  10000 * cnt (fun i => hit u.1 (u.2 i) 3) +
  1000000 * cnt (last u)

def check : Bool :=
  (step 0 (box,seed)).all fun r =>
    (step 1 r).all fun s =>
      (step 2 s).all fun u => decide (bound r s u ≤ 6020203)

-- Soundness of the enumeration. Only the forward implication from feasibility
-- is needed, so even the last eleven independent tests may overestimate.
noncomputable def scale (t : Nat) : ℝ := 1000000 * (sc t : ℝ)
def Represents (z : Val) (t : Nat) (f : Y) :=
  ∀ i, L.eval z (f i) = scale t * z (y i t)

theorem scale_pos (t : Nat) : (0 : ℝ) ≤ sc t := by
  simp [sc]

theorem axis_ok (z : Val) (t : T) : L.eval z (axis t) = z (x t) := by
  rcases t with ⟨_|_|_|_|m,h⟩ <;> first | omega | simp [axis,L.eval]

theorem input_ok (z : Val) (t : T) : L.eval z (input t) = scale t * z (x t) := by
  simp [input,axis_ok,scale]

theorem box_ok (hz : Feasible z) : Valid z box := by
  intro g hg
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hg
  have e := (boxX t).use hz
  have l := e.2.1 (0,1) rfl
  have u := e.2.2 (1,1) rfl
  norm_num [scalar] at l u
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl <;> simp [face,axis_ok,l,sub_nonneg.mpr u]

theorem seed_ok (hz : Feasible z) : Represents z 0 seed := by
  intro i
  obtain ⟨r,hd,he⟩ := starts i
  have e := r.use hz
  norm_num [linear,rowOK,scalar,one] at e
  have pos : (0:ℝ) < (initial i).2 := by exact_mod_cast hd
  have cast : 10*((initial i).1:ℝ) = i.val * ((initial i).2:ℝ) := by exact_mod_cast he
  have m : (10:ℝ)*z (y i 0) = i.val := by
    rw [e,← mul_div_assoc,div_eq_iff pos.ne']
    exact cast
  norm_num [seed,scale,sc]
  linarith only [m]

theorem delta_ok {t : T} {f : Y} (hf : Represents z t f) (i j : I) :
    L.eval z (delta f i j) = scale t *
      (if j < i then z (y i t)-z (y j t) else z (y j t)-z (y i t)) := by
  unfold delta
  split <;> simp [hf _,mul_sub]

theorem gather_ok (hz : Feasible z) (t : T) {f : Y} (hf : Represents z t f)
    {q : P} (hq : Valid z q) (i : I) (js : List I) :
    ∃ a ∈ gather t f q i js, Valid z a.q ∧
      (a.k:ℝ) = (js.map fun j => z (p j i t)).sum ∧
      L.eval z a.w = scale t * (js.map fun j => z (p j i t)*z (y j t)).sum := by
  induction js with
  | nil => exact ⟨_,List.mem_singleton_self _,hq,by simp,by simp⟩
  | cons j js ih =>
    obtain ⟨a,ha,hq',hk,hw⟩ := ih
    rcases ruleV hz t j i with ⟨ep,hd⟩|⟨ep,hd⟩
    · have hc : 0 ≤ L.eval z ((delta f i j).rev (150000*sc t)) := by
        rw [L.ev_rev,delta_ok hf]
        push_cast
        unfold scale
        linarith only [mul_le_mul_of_nonneg_left hd (scale_pos t)]
      obtain ⟨r,hr,vr⟩ := cut_ok hq' _ hc
      refine ⟨⟨r,a.w.plus (f j),a.k+1⟩,List.mem_flatMap.mpr ⟨a,ha,
        List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩,vr,?_,?_⟩
      · simp [hk,ep,add_comm]
      · simp [hw,hf j,ep,mul_add,add_comm]
    · have hc : 0 ≤ L.eval z ((delta f i j).inc (-150001*sc t)) := by
        rw [L.ev_inc,delta_ok hf]
        push_cast
        unfold scale
        linarith only [mul_le_mul_of_nonneg_left hd (scale_pos t)]
      obtain ⟨r,hr,vr⟩ := cut_ok hq' _ hc
      exact ⟨⟨r,a.w,a.k⟩,List.mem_flatMap.mpr ⟨a,ha,List.mem_append_right _
        (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩,vr,by simp [hk,ep],by simp [hw,ep]⟩

theorem raw_ok (hz : Feasible z) (t : T) {f : Y} (hf : Represents z t f)
    {q : P} (hq : Valid z q) (i : I) :
    ∃ a ∈ choices t f q i, Valid z a.q ∧ (a.k:ℝ) = z (n i t) ∧
      L.eval z a.w = scale t * z (sm i t) := by
  obtain ⟨a,ha,v,hk,hw⟩ := gather_ok hz t hf hq i ids
  obtain ⟨hn,hs⟩ := totals hz t i
  rw [hn,hs]
  let d := (input t).sub (f i)
  have ed : L.eval z d = scale t * (z (x t)-z (y i t)) := by
    simp [d,input_ok,hf i,mul_sub]
  rcases ruleC hz t i with ⟨ec,hu,hl⟩|⟨ec,h⟩
  · have l : 0 ≤ L.eval z (d.inc (150000 * sc t)) := by
      rw [L.ev_inc,ed]
      push_cast
      unfold scale
      linarith only [mul_le_mul_of_nonneg_left hl (scale_pos t)]
    have u : 0 ≤ L.eval z (d.rev (150000 * sc t)) := by
      rw [L.ev_rev,ed]
      push_cast
      unfold scale
      linarith only [mul_le_mul_of_nonneg_left hu (scale_pos t)]
    obtain ⟨r,hr,vr⟩ := cut_ok v _ l
    obtain ⟨s,ht,vt⟩ := cut_ok vr _ u
    refine ⟨⟨s,a.w.plus (input t),a.k+1⟩,List.mem_flatMap.mpr ⟨a,ha,List.mem_append_right _
      (List.mem_map.mpr ⟨s,List.mem_flatMap.mpr ⟨r,hr,ht⟩,rfl⟩)⟩,vt,?_,?_⟩
    · simp [ec,hk,add_comm]
    · simp [ec,hw,mul_add,input_ok,add_comm]
  · have off : ∃ r ∈ cut a.q (d.inc (-150001*sc t)) ++ cut a.q (d.rev (-150001*sc t)),
        Valid z r := by
      rcases h with h|h
      · have l : 0 ≤ L.eval z (d.inc (-150001*sc t)) := by
          rw [L.ev_inc,ed]
          push_cast
          unfold scale
          linarith only [mul_le_mul_of_nonneg_left h (scale_pos t)]
        obtain ⟨r,hr,vr⟩ := cut_ok v _ l
        exact ⟨r,List.mem_append_left _ hr,vr⟩
      · have u : 0 ≤ L.eval z (d.rev (-150001*sc t)) := by
          rw [L.ev_rev,ed]
          push_cast
          unfold scale
          linarith only [mul_le_mul_of_nonneg_left h (scale_pos t)]
        obtain ⟨r,hr,vr⟩ := cut_ok v _ u
        exact ⟨r,List.mem_append_right _ hr,vr⟩
    obtain ⟨r,hr,vr⟩ := off
    exact ⟨⟨r,a.w,a.k⟩,List.mem_flatMap.mpr ⟨a,ha,List.mem_append_left _
      (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩,vr,by simp [ec,hk],by simp [ec,hw]⟩

theorem memIds : ∀ i : I, i ∈ ids := by native_decide

theorem counts (hz : Feasible z) (t : T) (i : I) :
    1 ≤ z (n i t) ∧ z (n i t) ≤ 12 := by
  have hu := ((sums t i).1.use hz).2.2 (12,1) rfl
  norm_num [scalar] at hu
  refine ⟨?_,hu⟩
  rw [(totals hz t i).1]
  have hc : 0 ≤ z (c i t) := by
    rcases (switches t i).1.bit hz with e|e <;> simp [e]
  refine le_add_of_nonneg_of_le hc ?_
  have he := (refls t i).use hz
  norm_num [rowOK,linear,one,scalar] at he
  apply List.single_le_sum
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    rcases ruleV hz t j i with h|h <;> simp [h.1]
  · exact List.mem_map.mpr ⟨i,memIds i,he⟩

theorem divides : ∀ j : Fin 12, (27720 / (j.val+1)) * (j.val+1) = 27720 := by
  native_decide

theorem mean_ok (hz : Feasible z) (t : T) (i : I) (a : Acc)
    (hk : (a.k:ℝ) = z (n i t)) (hw : L.eval z a.w = scale t * z (sm i t)) :
    L.eval z (mean a) = scale (t.val+1) * z (y i (t.val+1)) := by
  obtain ⟨h1,h2⟩ := counts hz t i
  rw [← hk] at h1 h2
  norm_cast at h1 h2
  let j : Fin 12 := ⟨a.k-1,by omega⟩
  have hj : j.val+1 = a.k := by dsimp [j]; omega
  have hd := dyn (dynamics t i j) hz (by rw [hj]; exact hk.symm)
  rw [hj] at hd
  have ed := divides j
  rw [hj] at ed
  have eq : ((27720 / a.k : Nat) : ℝ) * a.k = 27720 := by exact_mod_cast ed
  rw [mean,L.ev_mul,hw,← hd]
  simp only [scale,sc,pow_succ,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat]
  calc
    _ = (((27720 / a.k : Nat) : ℝ) * a.k) *
          (1000000 * (↑((27720:ℤ)^t.val) : ℝ) * z (y i (t.val+1))) := by ring
    _ = _ := by rw [eq]; ring

theorem choices_ok (hz : Feasible z) (t : T) {f : Y} (hf : Represents z t f)
    {q : P} (hq : Valid z q) (i : I) :
    ∃ a ∈ choices t f q i, Valid z a.q ∧
       L.eval z (mean a) = scale (t.val+1) * z (y i (t.val+1)) := by
  obtain ⟨a,ha,v,hk,hw⟩ := raw_ok hz t hf hq i
  exact ⟨a,ha,v,mean_ok hz t i a hk hw⟩

theorem build_ok (hz : Feasible z) (t : T) {f : Y} (hf : Represents z t f)
    {q : P} (hq : Valid z q) (is : List I) :
    ∃ r ∈ build t f q is, Valid z r.1 ∧
      ∀ i ∈ is, L.eval z (r.2 i) = scale (t.val+1) * z (y i (t.val+1)) := by
  induction is with
  | nil => exact ⟨(q,seed),List.mem_singleton_self _,hq,by simp⟩
  | cons i is ih =>
    obtain ⟨r,hr,v,e⟩ := ih
    obtain ⟨a,ha,va,ea⟩ := choices_ok hz t hf v i
    rw [build]
    refine ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨a,ha,rfl⟩⟩,va,?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j; simpa using ea
    · simpa [eq] using e j ((List.mem_cons.mp hj).resolve_left eq)

theorem step_ok (hz : Feasible z) (t : T) (r : Node) (v : Valid z r.1)
    (e : Represents z t r.2) :
    ∃ u ∈ step t r, Valid z u.1 ∧ Represents z (t.val+1) u.2 := by
  obtain ⟨u,h,vu,eu⟩ := build_ok hz t e v ids.reverse
  exact ⟨u,h,vu,fun i => eu i (List.mem_reverse.mpr (memIds i))⟩

theorem hit_ok (hz : Feasible z) (t : T) (i : I) {q : P} (hq : Valid z q) (v : L)
    (e : L.eval z v = scale (t.val+1) * z (y i (t.val+1))) (hb : z (b i t) = 1) :
    hit q v (t.val+1) = true := by
  obtain ⟨_,r,s⟩ := scores t i
  have hu := r.use hz
  have hl := s.use hz
  norm_num [rowOK,linear,one,neg,scalar,hb] at hu hl
  unfold hit
  apply Bool.and_eq_true_iff.mpr
  have lo : (375001:ℝ) ≤ 1000000*z (y i (t.val+1)) := by linarith only [hl]
  have hi : (1000000:ℝ)*z (y i (t.val+1)) ≤ 624999 := by linarith only [hu]
  constructor
  · apply possible_ok hq 5
    rw [L.ev_inc,e]
    push_cast
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left lo (scale_pos (t.val+1))]
  · apply possible_ok hq 5
    rw [L.ev_rev,e]
    push_cast
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left hi (scale_pos (t.val+1))]

theorem mulSum (k : ℝ) (f : I → ℝ) (is : List I) :
    (is.map fun j => k * f j).sum = k * (is.map f).sum := by
  induction is with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem score_bound (hz : Feasible z) (t : T) (g : I → Bool)
    (hg : ∀ i, z (b i t) = 1 → g i = true) :
    z (nv t) ≤ 100^t.val * (cnt g : ℝ) := by
  have h := (weights t).use hz
  norm_num [rowOK,linear,scalar,one,zero,List.map_map,Function.comp_def] at h
  have e : z (nv t) = 100^t.val * (ids.map fun j => z (b j t)).sum := by
    rw [← mulSum,← sub_eq_zero,sub_eq_add_neg,List.sum_neg,List.map_map]
    exact h
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold cnt
  have cast (is : List I) : ((is.map (fun i => (g i).toNat)).sum : ℝ) =
      (is.map fun i => ((g i).toNat : ℝ)).sum := by
    induction is with
    | nil => simp
    | cons i is ih => simp [ih]
  rw [cast]
  apply List.sum_le_sum
  intro j _
  rcases (scores t j).1.bit hz with a|a
  · simp [a]
  · simp [a,hg j a]

theorem score_hit (hz : Feasible z) (t : T) {q : P} (hq : Valid z q)
    {f : Y} (hf : Represents z (t.val+1) f) :
    z (nv t) ≤ 100^t.val * (cnt (fun i => hit q (f i) (t.val+1)) : ℝ) :=
  score_bound hz t _ (fun i => hit_ok hz t i hq (f i) (hf i))

theorem score_last (hz : Feasible z) (u : Node) (hu : Valid z u.1) (eu : Represents z 3 u.2) :
    z (nv 3) ≤ 1000000 * (cnt (last u) : ℝ) := by
  have h := score_bound hz 3 (last u) (by
    intro i hi
    obtain ⟨a,ha,v,e⟩ := choices_ok hz 3 eu hu i
    exact List.any_eq_true.mpr ⟨a,ha,hit_ok hz 3 i v _ e hi⟩)
  change z (nv 3) ≤ (100:ℝ)^3 * (cnt (last u) : ℝ) at h
  norm_num at h
  exact h

theorem cost_data : model.objName = "Votes" ∧ model.offset = zero ∧
    model.objective = [(nv 0,neg),(nv 1,neg),(nv 2,neg),(nv 3,neg)] := by native_decide

theorem dual_of_check (hc : check = true) : Obligation := by
  intro z hz
  obtain ⟨r,hr,vr,er⟩ := step_ok hz 0 (box,seed) (box_ok hz) (seed_ok hz)
  obtain ⟨s,hs,vs,es⟩ := step_ok hz 1 r vr er
  obtain ⟨u,hu,vu,eu⟩ := step_ok hz 2 s vs es
  have cr := List.all_eq_true.mp hc r hr
  have cs := List.all_eq_true.mp cr s hs
  have cu : bound r s u ≤ 6020203 := of_decide_eq_true (List.all_eq_true.mp cs u hu)
  have bd : (bound r s u : ℝ) ≤ 6020203 := by exact_mod_cast cu
  have h0 := score_hit hz 0 vu er
  have h1 := score_hit hz 1 vu es
  have h2 := score_hit hz 2 vu eu
  have h3 := score_last hz u vu eu
  rw [objective_value,objective,cost_data.2.1,cost_data.2.2]
  norm_num [candidateValue,linear,scalar,neg,zero,bound] at bd h0 h1 h2 ⊢
  linarith only [bd,h0,h1,h2,h3]

-- The comparison arithmetic is not a claim of an exact primal solution.
theorem comparison :
    candidateValue = -6020203 ∧ dual = -6020203 ∧
    candidateValue * dual > 0 ∧ |candidateValue - dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| = 0 ∧
    |candidateValue - dual| / min |candidateValue| |dual| ≤ 1/10000 := by
  norm_num [candidateValue,dual]

def widths : Nat × Nat × Nat :=
  let a := step 0 (box,seed)
  let b' := a.flatMap (step 1)
  (a.length,b'.length,(b'.flatMap (step 2)).length)

theorem checked_widths : widths = (19,411,8739) := by native_decide

end R4

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  apply R4.dual_of_check
  native_decide
