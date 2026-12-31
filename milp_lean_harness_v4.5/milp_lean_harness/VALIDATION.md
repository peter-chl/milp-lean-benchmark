# Validate MILP Lean harness v4.5

Run these commands from the extracted `milp_lean_harness` directory. The suite uses the Python standard library. Put Lean 4.19.0 on PATH to include the two compact rejection tests, the bound reader test and the solution order test. Without Lean those four tests are skipped.

```sh
python3 -B milp.py --version
python3 -B -m unittest discover -v
bash verify_examples.sh
```

Expect `MILP Lean harness v4.5`. The release test checks the CLI banner, the documentation, and the archive link and extraction command in `SYSTEM_PROMPT.md` against `milp.VERSION`.

Run `python3 -B -m unittest -v test_bound_fields` for the three bound tests alone. They check the exact domains and malformed field handling in Python and Lean, plus the standalone fixed-field reader.

Run `python3 -B -m unittest -v test_solution_order` to check named solutions whose order differs from MPS column order. The fixtures exercise Nat, literal Real and compact Real projects with omitted and explicit zeros, automatic and explicit sparse mode, dense mode, and exact fractions. They check the generated nonzero list and the retained candidate text. With Lean available, the suite also compiles `Model`, `Reader` and `Inputs` for each representation, including the full `Source.solution_match` check.

The full suite also checks both literal profiles, compact Real generation, gzip inputs, exact fractions and explicit zeros, missing bounds, empty rows, signed ranges, CLI consistency, malformed records, payload changes and the feasibility tolerance boundary. Two compact tests deliberately supply invalid data and check that Lean rejects them. The coefficient test changes a valid coefficient and updates the hash. Decoding succeeds and `Source.model_match` must fail. The denominator test requires failure at `decoded_ok`. Expected error messages from these tests appear in the output. Check the suite exit status and final `OK`.

`verify_examples.sh` checks the two older standalone Std examples. To exercise the current Real verification and packaging path, use a new directory and a prebuilt Mathlib v4.19.0 checkout with `Mathlib.Tactic.Linarith`.

```sh
bash verify_compact.sh validation-compact /path/to/mathlib4
```

Omit the second argument to use Lake's configured dependency. The script checks the supplied vector and verifies the universal proof in a clean directory, packages the certificate and checks the extracted bytes. The expected result is `VERIFIED verified_milp: original_exact` with objective $-3/4$ and zero gap.

## Additional checks

For the tolerance-only boundary case run the following commands in a fresh directory. Append `--mathlib-dir PATH` to `preflight` and `verify` for a prebuilt checkout.

```sh
python3 -B milp.py preflight examples/rounded/rounded.mps -s examples/rounded/candidate.sol -o rounded
cp examples/rounded/Derivation.lean rounded/
python3 -B milp.py verify examples/rounded/rounded.mps -s examples/rounded/candidate.sol -o rounded
```

The expected status is `tolerance_only`. The equality residual is exactly the inclusive tolerance of $10^{-6}$. A zero tolerance run must reject the same vector.

To compare literal and compact models in separate directories, use the mixed example. It includes a signed range, an objective offset and a free column.

```sh
python3 -B milp.py prepare examples/mixed/mixed.mps -s examples/mixed/candidate.sol -o literal
python3 -B milp.py prepare examples/mixed/mixed.mps -s examples/mixed/candidate.sol --compact-real -o compact
python3 -B read_lean.py literal/Model.lean -o literal.json
python3 -B read_lean.py compact/Model.lean -o compact.json
python3 -B compare_models.py literal.json compact.json
python3 -B audit.py examples/mixed/mixed.mps compact/Model.lean
```

Both comparisons must report zero differences. The two `Inputs.lean` files must be identical. The model fingerprint comment changes in `Statement.lean`. Only Lean verification establishes `verified_inputs` or `verified_milp`.

## Larger instances

For a large Real model, try `preflight` with `--compact-real`. A larger `--stack-kib` may still be useful for deep proofs. Use the same setting at every step. Separate model compilation, input checks, statement evaluation and proof compilation when measuring memory. The generated standalone Lean source size alone does not determine peak memory use.
