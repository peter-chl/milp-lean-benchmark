import Std

namespace Portable

/-- Exact data format. Each scalar pair is numerator and positive denominator. -/
abbrev Scalar := Int × Nat
abbrev Terms := List (String × Scalar)
inductive Domain where | integer | continuous
inductive Direction where | min | max
inductive Sense where | eq | le | ge
structure Variable where
  name : String
  domain : Domain
  lower : Option Scalar
  upper : Option Scalar
structure Row where
  name : String
  sense : Sense
  rhs : Scalar
  signedRange : Option Scalar
  coefficients : Terms
structure MILP where
  direction : Direction
  objName : String
  offset : Scalar
  objective : Terms
  variables : List Variable
  rows : List Row

def budget : Row :=
  ⟨"budget", .le, (10,1), none, [("units",(2,1)), ("flow",(1,1))]⟩
def coverage : Row :=
  ⟨"coverage", .ge, (2,1), none, [("units",(1,1)), ("flow",(1,2)), ("enable",(4,1))]⟩
def balance : Row :=
  ⟨"balance", .eq, (-1,1), some (-3,1), [("units",(-1,1)), ("flow",(1,1))]⟩

def model : MILP :=
  ⟨.max, "COST", (1,4),
   [("units",(5,4)), ("flow",(-3,10)), ("enable",(-2,1))],
   [⟨"units", .integer, some (0,1), some (10,1)⟩,
    ⟨"flow", .continuous, none, none⟩,
    ⟨"enable", .integer, some (0,1), some (1,1)⟩],
   [budget, coverage, balance]⟩

end Portable
