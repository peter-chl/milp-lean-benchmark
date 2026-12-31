# Gap example

Lean 4.19.0 verified the generated 0.01% target for the supplied solution. The verified primal bound is 10,001 and the global lower bound is 10,000. The absolute gap is 1 and the relative gap is 0.01%. This certificate makes no exact optimality claim for the supplied solution.

The independent Python audit matched the named model. The Lean input checks and final theorem use `native_decide`, which trusts Lean's compiler and runtime. See the generated verification log for the axiom list. No optimization solver was used.
