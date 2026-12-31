import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic

open Portable MilpGoal.Statement

namespace NS1644855

/- The following independent description uses one-based indices throughout.
   The first element of each indexed array is unused. -/
def weights : Array Int := #[0,
   4, 6, 1, 6, 3, 9, 3, 6, 3, 9,
   5, 3, 5, 10, 5, 5, 5, 8, 6, 6,
   9, 7, 4, 2, 5, 8, 9, 3, 9, 9,
   10, 3, 3, 2, 7, 6, 5, 6, 5, 2,
   6, 6, 4, 7, 5, 9, 7, 8, 6, 10,
   8, 2, 4, 4, 8, 1, 10, 1, 8, 8,
   2, 6, 1, 8, 3, 1, 9, 6, 6, 7,
   6, 2, 3, 6, 9, 10, 10, 10, 3, 8,
   8, 3, 9, 7, 1, 1, 2, 9, 5, 6,
   10, 5, 5, 6, 1, 6, 10, 8, 9, 2]

def positions : Array Nat := #[0,
   34, 23, 19, 3, 2, 65, 6, 9, 8, 12,
   30, 16, 5, 17, 14, 11, 15, 37, 59, 20,
   38, 21, 47, 1, 52, 13, 26, 29, 28, 46,
   67, 31, 33, 7, 72, 70, 42, 25, 94, 89,
   87, 4, 74, 53, 44, 45, 10, 35, 98, 49,
   57, 81, 61, 43, 54, 55, 63, 78, 85, 60,
   64, 40, 36, 95, 18, 82, 86, 83, 96, 71,
   84, 69, 100, 32, 41, 99, 76, 50, 91, 79,
   51, 80, 73, 88, 22, 58, 66, 24, 27, 93,
   68, 97, 39, 92, 62, 56, 90, 77, 48, 75]

def ids := List.range' 1 100
def entries := List.range' 1 10000
def ix (i j : Nat) := (i - 1) * 100 + j
def label (s : String) (k : Nat) :=
  let n := toString k
  s ++ String.mk (List.replicate (4 - n.length) '0') ++ n
def names := ((List.range 30201).map (label "C")).toArray
def col (k : Nat) := names[k]?.getD ""
def wt (i : Nat) := weights[i]?.getD 0
def pos (j : Nat) := positions[j]?.getD 0

def term (k : Nat) (m : Int) : String × Scalar := (col k,(m,1))
def row (k : Nat) (s : Sense) (b : Int) (a : Terms) (span : Option Scalar := none) : Row :=
  ⟨label "R" k, s, (b,1), span, a⟩
def columns : List Variable :=
  ((List.range' 1 20200).map fun k => ⟨col k, .continuous, none, none⟩) ++
  (entries.map fun k => ⟨col (20200+k), .integer, some (0,1), some (1,1)⟩)
def square (f : Nat → Nat → Row) := ids.flatMap fun i => ids.map (f i)

def rows : List Row :=
  (ids.map fun j => row j .eq 0
    (term (20000+j) (-1) :: ids.map fun i => term (20200+ix i j) (wt i))) ++
  (entries.map fun k => row (100+k) .ge 0 [term k (-1),term (20200+k) 20]) ++
  (entries.map fun k => row (10100+k) .ge 0 [term k 1] (some (20,1))) ++
  (ids.map fun i => row (20100+i) .eq 1 (ids.map fun j => term (20200+ix i j) 1)) ++
  (ids.map fun j => row (20200+j) .eq 1 (ids.map fun i => term (20200+ix i j) 1)) ++
  (ids.map fun j =>
    let part := List.range' 1 j
    row (20300+j) .le 0
      ((ids.flatMap fun i => part.map fun k => term (ix i k) 1) ++
       (ids.map fun i => term (10000+ix i j) (-2)) ++
       (part.map fun k => term (20000+k) (-1)) ++
       (part.map fun k => term (20100+k) 1))) ++
  (square fun i j => row (20400+ix i j) .le 20
    ((ids.map fun k => term (ix i k) 1) ++ [term (10000+ix i j) 1])) ++
  (square fun i j => row (30400+ix i j) .le 0
    (term (10000+ix i j) 1 :: (List.range' i (101-i)).map fun k =>
      term (20200+ix k j) (-20))) ++
  (ids.map fun j => row (40400+j) .ge 0 [term (20100+j) 1]) ++
  ((List.range' 1 99).map fun j => row (40500+j) .le (-wt j)
    [term (20001+j) (-1),term (20100+j) (-1)]) ++
  ((List.range' 1 99).map fun j => row (40599+j) .ge (-wt j)
    [term (20001+j) (-1),term (20100+j) 1])

deriving instance DecidableEq for Domain, Sense, Variable, Row

theorem layout :
    model.variables = columns ∧ model.rows = rows ∧
    model.objName = "R40699" ∧ model.offset = (0,1) ∧
    model.objective = entries.map (fun k => term k (-1)) ∧
    model.variables.length = 30200 ∧ model.rows.length = 40698 ∧
    (model.rows.map fun r => r.coefficients.length).sum = 2110696 ∧
    (ids.map wt).sum = 573 := by native_decide

/- Exact transcription for the tables in proof.md. No value from this description
   enters the harness's assignment or any of its row tests. -/
def emptyIndices : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 33, 46]
def firstValue : Nat → Scalar
  | 16 => (188333333333333,10000000000000)
  | 29 => (13,1)
  | 40 => (143333333333333,10000000000000)
  | 47 => (183333333333333,50000000000000)
  | 59 => (29,2)
  | i => if emptyIndices.contains i then (0,1) else (20,1)
def secondValue : Nat → Scalar
  | 16 => (58333333333333,50000000000000)
  | 29 => (7,1)
  | 40 => (566666666666667,100000000000000)
  | 47 => (163333333333333,10000000000000)
  | 59 => (11,2)
  | i => if emptyIndices.contains i then (20,1) else (0,1)

def exceptions : Std.HashMap String Scalar := Std.HashMap.ofList [
   ("C10239",(-100,1)), ("C10391",(-40,1)), ("C10447",(-71,2)), ("C10459",(-180,1)), ("C10463",(-93,1)),
   ("C10537",(-140,1)), ("C10544",(-140,1)), ("C10550",(-140,1)), ("C10557",(-140,1)), ("C10587",(-326666666666667,10000000000000)),
   ("C10602",(-100,1)), ("C10621",(-100,1)), ("C10630",(-100,1)), ("C10654",(-100,1)), ("C10686",(-73,1)),
   ("C10696",(2,1)), ("C10737",(-183333333333333,100000000000000)), ("C10757",(-41666666666667,250000000000000)), ("C10802",(-941666666666667,10000000000000)), ("C10806",(-666666666666667,10000000000000)),
   ("C10820",(-33,2)), ("C10821",(-100,1)), ("C10831",(-100,1)), ("C10855",(-100,1)), ("C10902",(-120,1)),
   ("C10906",(-120,1)), ("C10929",(-746666666666667,10000000000000)), ("C10930",(-318333333333333,10000000000000)), ("C10934",(-221,2)), ("C10990",(-7,1)),
   ("C11004",(-113,2)), ("C11029",(-80,1)), ("C11030",(-80,1)), ("C11044",(-751666666666667,10000000000000)), ("C11068",(-80,1)),
   ("C11083",(-80,1)), ("C11118",(-140,1)), ("C11122",(-140,1)), ("C11128",(-140,1)), ("C11139",(-140,1)),
   ("C11143",(-140,1)), ("C11154",(-140,1)), ("C11155",(-130166666666667,1000000000000)), ("C11172",(-140,1)), ("C11180",(-41,2)),
   ("C11203",(-60,1)), ("C11209",(-60,1)), ("C11210",(-60,1)), ("C11218",(-60,1)), ("C11220",(-60,1)),
   ("C11221",(-73,2)), ("C11231",(-60,1)), ("C11310",(-40,1)), ("C11312",(-40,1)), ("C11316",(-40,1)),
   ("C11318",(-40,1)), ("C11321",(-40,1)), ("C11322",(-40,1)), ("C11333",(-40,1)), ("C11343",(-286666666666667,10000000000000)),
   ("C11420",(-100,1)), ("C11422",(-74,1)), ("C11426",(-50,1)), ("C11428",(-100,1)), ("C11433",(-100,1)),
   ("C11457",(-100,1)), ("C11472",(-14,1)), ("C11507",(-111,2)), ("C11511",(-120,1)), ("C11515",(-120,1)),
   ("C11526",(-120,1)), ("C11550",(-120,1)), ("C11621",(-40,1)), ("C11628",(-40,1)), ("C11632",(-40,1)),
   ("C11633",(-40,1)), ("C11638",(-40,1)), ("C11651",(-40,1)), ("C11668",(-40,1)), ("C11712",(-41,4)),
   ("C11714",(-60,1)), ("C11715",(-60,1)), ("C11717",(-60,1)), ("C11738",(-60,1)), ("C11744",(-60,1)),
   ("C11766",(-60,1)), ("C11810",(-123,2)), ("C11811",(-80,1)), ("C11814",(-80,1)), ("C11816",(-80,1)),
   ("C11817",(-80,1)), ("C11833",(-80,1)), ("C11846",(-80,1)), ("C11851",(-80,1)), ("C11863",(-80,1)),
   ("C11880",(-80,1)), ("C11908",(-80,1)), ("C11909",(-60,1)), ("C11910",(-80,1)), ("C11912",(-80,1)),
   ("C11914",(-137,4)), ("C11926",(-80,1)), ("C11946",(-80,1)), ("C11951",(-80,1)), ("C12008",(-57,1)),
   ("C12019",(-100,1)), ("C12029",(-100,1)), ("C12037",(-100,1)), ("C12038",(-100,1)), ("C12046",(-648333333333333,10000000000000)),
   ("C12066",(-100,1)), ("C12074",(-69,1)), ("C12114",(-40,1)), ("C12116",(-40,1)), ("C12117",(-40,1)),
   ("C12133",(-40,1)), ("C12137",(-40,1)), ("C12139",(-40,1)), ("C12146",(-40,1)), ("C12150",(-286666666666667,10000000000000)),
   ("C12203",(-40,1)), ("C12209",(-40,1)), ("C12214",(-40,1)), ("C12215",(-40,1)), ("C12217",(-40,1)),
   ("C12218",(-40,1)), ("C12223",(-40,1)), ("C12228",(-301666666666667,10000000000000)), ("C12229",(-40,1)), ("C12239",(-40,1)),
   ("C12259",(-40,1)), ("C12314",(-40,1)), ("C12316",(-205833333333333,10000000000000)), ("C12412",(-60,1)), ("C12420",(-60,1)),
   ("C12503",(-60,1)), ("C12523",(-60,1)), ("C12544",(-60,1)), ("C12594",(-20,1)), ("C12606",(-100,1)),
   ("C12617",(-830833333333333,10000000000000)), ("C12619",(-100,1)), ("C12623",(-100,1)), ("C12643",(-100,1)), ("C12649",(-100,1)),
   ("C12651",(-811666666666667,10000000000000)), ("C12705",(-79,2)), ("C12713",(-60,1)), ("C12723",(-60,1)), ("C12738",(-60,1)),
   ("C12815",(-180833333333333,10000000000000)), ("C12823",(-40,1)), ("C12827",(-258333333333333,50000000000000)), ("C12831",(-116666666666667,100000000000000)), ("C13011",(-20,1)),
   ("C13103",(-60,1)), ("C13111",(-60,1)), ("C13119",(-60,1)), ("C13120",(-60,1)), ("C13127",(-60,1)),
   ("C13131",(-60,1)), ("C13211",(-23,1)), ("C13213",(-305833333333333,10000000000000)), ("C13223",(-40,1)), ("C13231",(-40,1)),
   ("C13247",(-40,1)), ("C13249",(-40,1)), ("C13311",(-20,1)), ("C13315",(-20,1)), ("C13323",(-20,1)),
   ("C13327",(-20,1)), ("C13383",(-20,1)), ("C13401",(-40,1)), ("C13403",(-371666666666667,10000000000000)), ("C13416",(-40,1)),
   ("C13419",(-40,1)), ("C13437",(-40,1)), ("C13501",(-60,1)), ("C13507",(-60,1)), ("C13511",(-60,1)),
   ("C13519",(-60,1)), ("C13531",(-60,1)), ("C13601",(-20,1)), ("C13671",(-20,1)), ("C13703",(-60,1)),
   ("C13718",(-60,1)), ("C13722",(-60,1)), ("C13730",(-60,1)), ("C13801",(-100,1)), ("C13806",(-100,1)),
   ("C13830",(-100,1)), ("C13838",(-416666666666667,10000000000000)), ("C13901",(-20,1)), ("C13940",(-20,1)), ("C13949",(-20,1)),
   ("C13971",(-20,1)), ("C14071",(-353333333333333,10000000000000)), ("C14171",(-60,1)), ("C14201",(-20,1)), ("C14419",(-40,1)),
   ("C14443",(-40,1)), ("C14471",(-40,1)), ("C14619",(-116666666666667,10000000000000)), ("C14633",(-171666666666667,10000000000000)), ("C14650",(-20,1)),
   ("C14673",(-20,1)), ("C14687",(-20,1)), ("C14718",(-15,4)), ("C15001",(-20,1)), ("C15101",(-20,1)),
   ("C15181",(-20,1)), ("C15555",(-20,1)), ("C15571",(-20,1)), ("C15639",(-916666666666667,100000000000000)), ("C15949",(-20,1)),
   ("C16727",(-20,1)), ("C16790",(-20,1)), ("C16806",(-20,1)), ("C16827",(-20,1)), ("C16831",(-20,1)),
   ("C16855",(-20,1)), ("C16927",(-20,1)), ("C17127",(-20,1)), ("C17201",(-20,1)), ("C17227",(-20,1)),
   ("C17285",(-27,2)), ("C17327",(-20,1)), ("C17427",(-40,1)), ("C17802",(-20,1)), ("C17815",(-20,1)),
   ("C17927",(-20,1)), ("C18127",(-40,1)), ("C18324",(-33,2)), ("C18374",(-20,1)), ("C18468",(-20,1)),
   ("C18490",(-20,1)), ("C18694",(-20,1)), ("C19212",(-20,1)), ("C19219",(-20,1)), ("C19227",(-20,1)),
   ("C19412",(-20,1)), ("C19427",(-20,1)), ("C19431",(-20,1)), ("C19488",(-11,2)), ("C19508",(-40,1)),
   ("C19512",(-40,1)), ("C19543",(-40,1)), ("C19706",(-20,1)), ("C19727",(-20,1)), ("C19914",(-20,1)),
   ("C19927",(-20,1)), ("C19931",(-20,1)), ("C19939",(-20,1))]

def transcription : Terms :=
  let grid := fun (base : Nat) (v : Nat → Nat → Scalar) =>
    ids.flatMap fun i => ids.map fun j => (col (base + ix i j), v i j)
  let xs := grid 0 fun i j => if i = pos j then firstValue i else (0,1)
  let ys := grid 10000 fun i j =>
    exceptions.getD (col (10000+ix i j)) (if i ≤ pos j then secondValue i else (0,1))
  let zs := ids.map fun j => term (20000+j) (wt (pos j))
  let us := grid 20200 fun i j => if i = pos j then (1,1) else (0,1)
  (xs ++ ys ++ zs ++ us).filter fun t => t.2.1 != 0

theorem transcription_ok :
    Source.nonzero = transcription ∧ Source.nonzero.length = 2666 ∧
    ((Source.supplied.splitOn "\n").filter (fun s => !s.trim.isEmpty)).length = 2667 ∧
    model.variables.length - Source.nonzero.length = 27534 ∧ exceptions.size = 253 ∧
    (ids.map pos).mergeSort (· ≤ ·) = ids ∧
    (-152433333333333 / 100000000000 : ℚ) ≠ candidateValue ∧
    candidateValue - dual = 11 / 150000000000000 ∧
    100 * (|candidateValue - dual| / min |candidateValue| |dual|) =
      1100 / 228649999999999989 ∧
    |candidateValue - dual| / min |candidateValue| |dual| < 1 / 10000 := by
  native_decide

theorem header :
    Source.records = some (some (-152433333333333,100000000000),Source.nonzero) :=
  Source.solution_match.1

def residuals : Terms := [
   ("R20302",(1,12500000000000)), ("R20303",(1,12500000000000)), ("R20306",(7,50000000000000)),
   ("R20319",(1,25000000000000)), ("R20328",(1,25000000000000)), ("R20329",(1,25000000000000)),
   ("R20331",(1,25000000000000)), ("R20333",(1,25000000000000)), ("R20338",(1,25000000000000)),
   ("R20339",(1,25000000000000)), ("R20343",(1,10000000000000)), ("R20344",(1,10000000000000)),
   ("R20350",(1,50000000000000)), ("R20351",(1,10000000000000)), ("R20355",(7,10000000000000)),
   ("R20357",(9,250000000000000))]

def failing : List (String × Sense × Option Scalar × ℚ) :=
  model.rows.filterMap fun r =>
    if rowCheck originalQ 0 r then none
    else some (r.name, r.sense, r.signedRange, qlinear originalQ r.coefficients - qscalar r.rhs)

theorem diagnostics :
    (∀ v ∈ model.variables, variableCheck originalQ 0 v) ∧
    failing = residuals.map (fun p => (p.1, .le, none, qscalar p.2)) ∧
    residuals.length = 16 ∧
    (∀ p ∈ residuals, 0 < qscalar p.2 ∧ qscalar p.2 ≤ 7 / 10000000000000) ∧
    ("R20355", (7,10000000000000)) ∈ residuals := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

theorem arithmetic :
    (ids.map (fun j => wt (pos j))).sum = 573 ∧
    (∀ j ∈ List.range' 1 99, wt (pos (j+1)) = wt j) ∧
    (ids.map (fun i => qscalar (firstValue i))).sum = -candidateValue ∧
    ((List.range' 1 55).map (fun j => qscalar (firstValue (pos j)))).sum =
      (15749999999999999 / 25000000000000 : ℚ) ∧
    (ids.map (fun i => originalQ (col (10000+ix i 55)))).sum =
      (15999999999999963 / 100000000000000 : ℚ) ∧
    ((List.range' 1 55).map (fun j => wt (pos j))).sum = 310 ∧
    candidateValue < 0 ∧ dual < candidateValue ∧
    (ids.filter (fun i => firstValue i == (20,1))).length = 73 ∧
    (ids.filter (fun i => firstValue i == (0,1))).length = 22 := by native_decide

/- Signed multipliers for a sum of inequalities oriented ≤.
   R0001–R0100, R20101–R20200, R20400, every hundredth row from
   R20500 to R30400, and R40401–R40500. -/
def factors : List (String × ℚ) :=
  (ids.map fun j => (label "R" j, -1)) ++
  (ids.map fun i => (label "R" (20100+i), (wt i : ℚ))) ++
  [("R20400",1)] ++
  (ids.map fun i => (label "R" (20400+100*i), 2)) ++
  (ids.map fun j => (label "R" (40400+j), -1))

def factorTable := Std.HashMap.ofList factors
def mult (r : Row) : ℚ := factorTable.getD r.name 0
def selected := model.rows.filter fun r => mult r != 0

def allowed (r : Row) (k : ℚ) : Bool :=
  match r.sense, r.signedRange with
  | .eq, none => true
  | .le, none => decide (0 ≤ k)
  | .ge, none => decide (k ≤ 0)
  | _, some _ => false

theorem oriented (x : Val) (r : Row) (k : ℚ)
    (hr : rowOK x r) (hk : allowed r k = true) :
    (k : ℝ) * linear x r.coefficients ≤ (k : ℝ) * scalar r.rhs := by
  rcases r with ⟨n, s, b, span, ts⟩
  cases span with
  | some _ => cases s <;> simp [allowed] at hk
  | none =>
    cases s with
    | eq =>
      change linear x ts = scalar b at hr
      exact le_of_eq (congrArg (fun v : ℝ => (k : ℝ) * v) hr)
    | le =>
      change linear x ts ≤ scalar b at hr
      simp [allowed] at hk
      exact mul_le_mul_of_nonneg_left hr (Rat.cast_nonneg.mpr hk)
    | ge =>
      change scalar b ≤ linear x ts at hr
      simp [allowed] at hk
      exact mul_le_mul_of_nonpos_left hr (Rat.cast_nonpos.mpr hk)

/- Preserve the original column keys in all intermediate linear forms. -/
abbrev Form := List (String × ℚ)
def scale (k : ℚ) (a : Terms) : Form := a.map fun t => (t.1, k * qscalar t.2)
noncomputable def value (x : Val) (ts : Form) : ℝ :=
  (ts.map fun t => (t.2 : ℝ) * x t.1).sum

theorem value_append (x : Val) (a b : Form) :
    value x (a ++ b) = value x a + value x b := by
  simp only [value, List.map_append, List.sum_append]

theorem value_cons (x : Val) (n : String) (q : ℚ) (a : Form) :
    value x ((n,q)::a) = (q : ℝ) * x n + value x a := by
  simp only [value, List.map_cons, List.sum_cons]

theorem value_scale (x : Val) (k : ℚ) (a : Terms) :
    value x (scale k a) = (k : ℝ) * linear x a := by
  induction a with
  | nil => simp [value, scale, linear]
  | cons t a ih =>
    change value x ((t.1,k*qscalar t.2)::scale k a) =
      (k : ℝ) * linear x (t::a)
    rw [value_cons, ih]
    simp only [linear, List.map_cons, List.sum_cons, castScalar, Rat.cast_mul,
      mul_add, mul_assoc]

def lhs (rs : List Row) : Form := rs.flatMap fun r => scale (mult r) r.coefficients
def rhs (rs : List Row) : ℚ := (rs.map fun r => mult r * qscalar r.rhs).sum

theorem add_rows (x : Val) (rs : List Row)
    (good : ∀ r ∈ rs, rowOK x r ∧ allowed r (mult r) = true) :
    value x (lhs rs) ≤ (rhs rs : ℝ) := by
  induction rs with
  | nil => simp [value,lhs,rhs]
  | cons r rs ih =>
    obtain ⟨hr,hk⟩ := good r (List.mem_cons_self ..)
    have ht := ih (fun s hs => good s (List.mem_cons_of_mem _ hs))
    have h := oriented x r (mult r) hr hk
    rw [castScalar] at h
    change value x (scale (mult r) r.coefficients ++ lhs rs) ≤
      ((mult r * qscalar r.rhs + rhs rs : ℚ) : ℝ)
    rw [value_append, value_scale, Rat.cast_add, Rat.cast_mul]
    exact add_le_add h ht

/- 'cancel' maintains a partial coefficient for one column. It may
   switch columns only when the previous partial coefficient vanishes. -/
def cancel (name : String) (q : ℚ) : Form → Bool
  | [] => decide (q = 0)
  | (m,s)::ts =>
    if name = m then cancel name (q+s) ts
    else decide (q = 0) && cancel m s ts

theorem cancel_sound (x : Val) (ts : Form) (n : String) (q : ℚ)
    (h : cancel n q ts = true) : (q : ℝ) * x n + value x ts = 0 := by
  induction ts generalizing n q with
  | nil =>
    simp [cancel] at h
    simp [h, value]
  | cons t ts ih =>
    obtain ⟨m,s⟩ := t
    rw [value_cons]
    by_cases he : n = m
    · subst m
      simp only [cancel, if_pos rfl] at h
      rw [← add_assoc, ← add_mul, ← Rat.cast_add]
      exact ih n (q+s) h
    · simp [cancel,he] at h
      rw [h.1, Rat.cast_zero, zero_mul, zero_add]
      exact ih m s h.2

def ordered (ts : Form) := ts.mergeSort fun a b => decide (a.1 ≤ b.1)

theorem zero_form (x : Val) (ts : Form) (h : cancel "" 0 (ordered ts) = true) :
    value x ts = 0 := by
  have perm : (ordered ts).Perm ts := List.mergeSort_perm _ _
  have eq : value x (ordered ts) = value x ts :=
    (perm.map fun (t : String × ℚ) => (t.2 : ℝ) * x t.1).sum_eq
  have hh := cancel_sound x (ordered ts) "" 0 h
  simpa only [Rat.cast_zero, zero_mul, zero_add, eq] using hh

/- Verify the named list, the admissible signs, the total RHS, and every
   coefficient after adding three copies of the objective to the LHS. -/
theorem certificate :
    selected.map (fun r => (r.name, mult r)) = factors ∧
    (∀ r ∈ selected, allowed r (mult r) = true) ∧
    rhs selected = 4573 ∧
    cancel "" 0 (ordered (scale 3 model.objective ++ lhs selected)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

theorem conclude (a b : ℝ) (h : b ≤ 4573) (e : 3 * a + b = 0) :
    (dual : ℝ) ≤ scalar (0,1) + a := by
  norm_num [dual, scalar]
  linarith

end NS1644855

open NS1644855

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x hx
  obtain ⟨_, signs, total, cancels⟩ := certificate
  have ub := add_rows x selected (fun r hr =>
    ⟨hx.2 r (List.mem_filter.mp hr).1, signs r hr⟩)
  rw [total, Rat.cast_ofNat] at ub
  have eq := zero_form x _ cancels
  rw [value_append, value_scale, Rat.cast_ofNat] at eq
  rw [objective, layout.2.2.2.1]
  exact conclude _ _ ub eq
