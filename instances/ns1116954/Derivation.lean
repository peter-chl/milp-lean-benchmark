import Statement

open Portable
open MilpGoal.Statement

-- Check the finite descriptions and activity table in proof.md against the
-- original compact model. No part of the matrix is replaced in the goal.
namespace Ns1116954

deriving instance DecidableEq for Domain, Sense, Variable, Row

def nameOf (letter : String) (i : Nat) : String :=
  let s := toString i
  letter ++ String.mk (List.replicate (4 - s.length) '0') ++ s

def columns : List Variable :=
  (List.range 12648).map fun k =>
    ⟨nameOf "C" (k+1), if k < 5166 then .continuous else .integer,
      some (0,1), some (1,1)⟩

def w : List Nat :=
  [2,4,4,4,1,2,2,2,3,4,2,3,6,
   2,2,4,2,4,5,4,4,2,2,4,5,2,
   4,2,2,2,2,2,2,4,5,7,2,3,4]

def d : List Nat :=
  [4,6,10,10,8,8,8,9,8,8,8,7,4,
   6,5,6,6,6,4,6,4,3,3,3,5,5,
   3,2,4,2,4,4,4,4,4,4,2,1,2]

def B := List.range 39
def T := List.range 6

-- Each element is ((b,j), h(b,j)) in the notation of proof.md.
def indexed : List ((Nat × Nat) × Nat) :=
  (B.flatMap fun b =>
    (B.filter fun j => decide (w[j]?.getD 0 ≤ d[b]?.getD 0 ∧ b ≠ j+3)).map
      fun j => (b,j)).zipIdx

def U (p t : Nat) := 1 + 6*p + t
def Y (h t : Nat) := 5167 + 6*h + t
def Z (b : Nat) := 12610 + b
def pairIndex (j k : Nat) := 120 + j*(77-j)/2 + (k-j-1)

abbrev Form := Sense × Int × List (Nat × Int)

-- R0001, then R0002 through R6781
def first : List Form :=
  let row1 : Form := (.eq, -10, (B.drop 3).map fun b => (Z b,-1))
  let rest : List Form := indexed.flatMap fun ((b,_),h) =>
    if b < 3 then [] else T.map fun t => (.le, 0, [(Y h t,1), (Z b,-1)])
  row1 :: rest

-- R6782 through R7015
def weighted : List Form :=
  B.flatMap fun b =>
    let bound : Int := (d[b]?.getD 0 : Nat)
    let group := indexed.filter fun e => e.1.1 == b
    T.map fun t =>
      let a : List (Nat × Int) := group.map fun ((_,j),h) =>
        (Y h t, (w[j]?.getD 0 : Nat))
      if b < 3 then (.le,bound,a) else (.le,0,a ++ [(Z b,-bound)])

-- R7016 through R7249
def equalities : List Form :=
  B.flatMap fun j =>
    let group := indexed.filter fun e => e.1.2 == j
    T.map fun t =>
      let a : List (Nat × Int) := group.map fun (_,h) => (Y h t,1)
      (.eq, 1, a ++ (if j < 36 then [(Z (j+3),1)] else []))

-- R7250 through R8490
def sixTerms : List Form :=
  indexed.map fun ((b,_),h) =>
    let a : List (Nat × Int) := T.map fun t => (Y h t,1)
    if b < 3 then (.le,1,a) else (.le,0,a ++ [(Z b,-1)])

-- R8491 through R131130
def triples : List Form :=
  B.flatMap fun b =>
    let group := indexed.filter fun e => e.1.1 == b
    group.flatMap fun ((_,j),h) =>
      group.flatMap fun ((_,k),m) =>
        if j < k then
          T.map fun t =>
            (.ge,-1,[(U (pairIndex j k) t,1), (Y h t,-1), (Y m t,-1)])
        else []

-- R131131 through R131991
def last : List Form :=
  (List.range 861).map fun p => (.le,1,T.map fun t => (U p t,1))

def rows : List Row :=
  let forms := first ++ weighted ++ equalities ++ sixTerms ++ triples ++ last
  (forms.zipIdx 1).map fun ((sense,rhs,terms),i) =>
    ⟨nameOf "R" i, sense, (rhs,1), none, terms.map fun (c,a) => (nameOf "C" c,(a,1))⟩

theorem matrix_description :
    model.variables = columns ∧ model.rows = rows ∧
    indexed.length = 1241 ∧ (indexed.filter (fun e => e.1.1 < 3)).length = 111 ∧
    model.rows.length = 131991 ∧
    (model.rows.foldl (fun n r => n + r.coefficients.length) 0) = 410582 ∧
    (model.variables.filter (fun v => decide (v.domain = .integer))).length = 7482 := by
  native_decide

-- The support is transcribed in MPS column order and checked against Inputs.
def support : List Nat :=
  [[2009,2021,2038,2043,2049,2080,2095,2106,2114,2123,2128,2143,
    2150,2380,2387,2389,2408,2420,2448,2479,2489,2517,2558,2577,
    2587,2634,2657,2730,2736,2794,2808,2831,2833,2854,2860,2881,
    2918,2937,2970,2983,3003,3010,3035,3252,3256,3263,3284,3304,
    3369,3374,3389,3391,3413,3424,3438,3450,3451,3496,3546,3556,
    3599,3605,3658,3675,3679,3701,3714,3749,3756,3919,3929,3955],
   [3969,4010,4020,4077,4081,4088,4127,4136,4149,4178,4186,4195,
    4202,4213,4239,4247,4279,4306,4312,4322,4340,4358,4372,4437,
    4446,4449,4489,4565,4579,4606,4642,4667,4671,4693,4701,4710,
    4719,4730,4785,4790,4812,4879,4889,4908,4916,4955,4962,4963,
    4994,5002,5025,5080,5094,5103,5120,5164,5243,5257,5285,5287,
    5294,5302,5326,5334,5337,5346,5355,5421,5426,5432,5440,5454],
   [5490,5543,5554,5565,5575,5591,5639,5651,5658,5663,5667,5686,
    5709,5719,5726,5736,5746,5765,5775,5779,5797,5804,5818,5822,
    5832,5866,5875,5893,5908,5915,5928,5939,5942,5950,5963,5967,
    5973,5983,5994,5998,6008,6036,6056,6108,6125,6139,6148,6169,
    6180,6188,6196,6200,6229,6255,6263,6285,6324,6343,6350,6374,
    6383,6432,6437,6441,6447,6451,6465,6485,6499,6508,6514,6560],
   [6565,6574,6596,6601,6608,6624,6627,6635,6640,6681,6700,6706,
    6738,6743,6776,6804,6810,6833,6847,6861,6865,6873,6882,6896,
    6901,6923,6929,6932,6940,6946,6963,7005,7025,7053,7059,7066,
    7078,7088,7111,7127,7130,7154,7159,7170,7188,7465,7474,7480,
    7512,7532,7561,7571,7575,7584,7596,7601,7609,7629,7640,8577,
    8595,8610,8633,8646,8650,8665,8674,8690,8714,8729,8737,9680],
   [9699,9706,9717,9731,9734,9762,9774,9793,12531,12535,12570,12574,
    12578,12605,12613,12614,12615,12616,12617,12618,12620,12625,12630,12648]].flatten

def entryLines := (Source.supplied.splitOn "\n").filter fun s =>
  !(s.trim.isEmpty) && !(s.trim.startsWith "=obj=")

theorem supplied_values :
    Source.nonzero = support.map (fun i => (nameOf "C" i, (1,1))) ∧
    support.length = 312 ∧ entryLines.length = 312 ∧
    model.variables.length - support.length = 12336 ∧
    ∀ k ∈ List.range 12648, Source.lookup (nameOf "C" (k+1)) =
      (if support.contains (k+1) then (1,1) else (0,1)) := by
  native_decide

abbrev Histogram := List (ℚ × Nat)

def record (a : ℚ) : Histogram → Histogram
  | [] => [(a,1)]
  | (v,n)::tail =>
    if a < v then (a,1)::(v,n)::tail
    else if a = v then (v,n+1)::tail
    else (v,n)::record a tail

def histogram (rs : List Row) : Histogram :=
  rs.foldl (fun counts r => record (qlinear originalQ r.coefficients) counts) []

def byInterval (rs : List Row) : List Nat → List Histogram
  | [] => []
  | n::ns => histogram (rs.take n) :: byInterval (rs.drop n) ns

theorem activities :
    byInterval model.rows [1,6780,6,6,6,216,234,111,1130,122640,861] =
      [[(-10,1)], [(-1,1997),(0,4783)], [(4,6)], [(5,4),(6,2)], [(9,2),(10,4)],
       [(-2,3),(-1,18),(0,195)], [(1,234)], [(0,70),(1,41)], [(-1,222),(0,908)],
       [(-1,6114),(0,112881),(1,3645)], [(0,733),(1,128)]] := by
  native_decide

def contributions (i : Nat) : Terms :=
  match model.rows[i-1]? with
  | some r => r.coefficients.filter fun t => Source.lookup t.1 != (0,1)
  | none => []

theorem examples :
    contributions 1 =
      [12613,12614,12615,12616,12617,12618,12620,12625,12630,12648].map
        (fun i => (nameOf "C" i, (-1,1))) ∧
    contributions 6800 =
      [("C5875",(3,1)),("C5893",(3,1)),("C5983",(4,1)),("C12613",(-10,1))] ∧
    contributions 8491 = [] := by
  native_decide

-- The entire objective row, including the constant from the MPS RHS.
theorem cost_data :
    model.objName = "R131992" ∧ model.offset = (0,1) ∧ model.objective = [] := by
  native_decide

theorem value_zero (x : Val) : objective x = 0 := by
  rw [objective, cost_data.2.1, cost_data.2.2]
  simp [scalar, linear]

theorem lower_bound (x : Val) : (dual : ℝ) ≤ objective x := by
  rw [value_zero]
  simp [dual]

-- A missing value denotes an infinite relative gap.
def relativeGap (p q : ℚ) : Option ℚ :=
  if p = 0 ∧ q = 0 then some 0
  else if 0 < p*q then some (|p-q| / min |p| |q|)
  else none

theorem gap_calculation :
    candidateValue = 0 ∧ dual = 0 ∧ |candidateValue - dual| = 0 ∧
    relativeGap candidateValue dual = some 0 ∧ (0 : ℚ) ≤ 1/10000 := by
  native_decide

end Ns1116954

#print axioms Ns1116954.matrix_description
#print axioms Ns1116954.supplied_values
#print axioms Ns1116954.activities
#print axioms Ns1116954.examples
#print axioms Ns1116954.gap_calculation

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  intro x _
  rw [objective_value]
  -- Both candidateValue and dual are definitionally the rational zero.
  exact Ns1116954.lower_bound x
