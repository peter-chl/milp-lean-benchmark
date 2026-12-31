import Model

-- Generated proof obligation. Prove MilpGoal.Infeasible.Target in a separate file.
-- SHA-256 of Model.lean: ca2129008d60687e4652b7ea079a742d8651ed2e00b1849ada5bbce5a0e82b36
namespace MilpGoal.Infeasible

open Cert

def objective (x : Val) : Nat := eval x model.obj

-- Infeasibility
def Target : Prop := ¬ ∃ x : Val, Feasible x

end MilpGoal.Infeasible
