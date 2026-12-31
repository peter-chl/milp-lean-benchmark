# Compact example verification report

The Real profile uses the optional compact encoding. The supplied assignment is `original_exact`. At the default tolerance of $10^{-6}$ there are no omitted values and no violations of integrality, bounds or rows. The largest residual is zero. The objective header agrees with the evaluated objective. The model has no integer markers.

The supplied objective and global lower bound are both $-3/4$. This proves exact optimality, hence both gaps are zero and the 0.01% threshold is met. Infeasibility is inapplicable.

The checked build uses Lean 4.19.0 and Mathlib v4.19.0. The dependencies of `verified_milp` are `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The computation with `native_decide` trusts the Lean compiler and runtime. Input correspondence is for this instance under the documented parser conventions.

Run the following from the harness directory with a new output path. For a prebuilt Mathlib checkout append `--mathlib-dir PATH` to preflight and verify.

```sh
python3 -B milp.py preflight examples/compact/compact.mps -s examples/compact/candidate.sol --compact-real -o compact
cp examples/compact/Derivation.lean examples/compact/proof.md examples/compact/report.md compact/
python3 -B milp.py verify examples/compact/compact.mps -s examples/compact/candidate.sol --compact-real -o compact --package compact.zip
```
