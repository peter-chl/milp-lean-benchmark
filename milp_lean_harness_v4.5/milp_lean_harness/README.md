# MILP Lean harness v4.5

**Named solutions in any order** — Supply the original file as written. The generator uses MPS column order for the internal list of nonzero pairs in `Inputs.lean`, matching Lean's independent reader. Names, exact values and the normalized solution text are preserved. If an older project failed `Source.solution_match` because of ordering, regenerate it from the original inputs in a fresh directory.

The Python and Lean readers accept an optional fourth field on named `FR` and `BV` bounds. Its value must be exactly zero for `FR` or exactly one for `BV`. For example, `FR BOUND1 C0000001 .000000` leaves the variable free and `BV BOUND1 C0000002 1.000000` declares a binary variable. The original three-field forms remain valid. No preprocessing or extra flag is needed.

Turn a free-field MPS file and an optional named solution into a Lean 4 project. The harness generates the input checks, statement and certificate. The only Lean proof file you supply is `Derivation.lean`. A complete package also needs `proof.md` and `report.md`.

**Compact Real models** — Use `--compact-real` for large Real-profile models. It moves the matrix, objective and column records into an exact text file. Lean decodes it and checks the entire model against an independent parse of the MPS. The default literal mode preserves existing proofs that use named Lean row constants.

[Audit and format](AUDIT.md) · [Validation](VALIDATION.md) · [Agent instructions](SYSTEM_PROMPT.md) · [Release notes](CHANGELOG.md)

## Get started

Use Python 3.10 or newer with its standard library. Put Lean 4.19.0 and the matching Lake on PATH. The Real profile requires Mathlib v4.19.0. Run commands below from the extracted `milp_lean_harness` directory.

```sh
python3 -B milp.py --version
python3 -B milp.py --help
```

The version command should print `MILP Lean harness v4.5` for the release archive `milp_lean_harness_v4.5.zip`.

### Run the complete compact example

The example includes a mixed-integer MPS, named candidate, exact optimality proof and Markdown files. It exercises a fractional objective, an offset and a signed range. Choose a new directory for the run.

```sh
bash verify_compact.sh compact-demo
```

For offline operation, give the script the absolute path to a built Mathlib v4.19.0 checkout as the second argument. For example, run `bash verify_compact.sh offline-demo /path/to/mathlib4`. The example needs `Mathlib.Tactic.Linarith` in addition to the normal Real dependencies. Without a checkout, Lake may download and build dependencies.

The script runs preflight, checks the generated files, verifies the proof, creates `compact-demo/compact.zip`, extracts it and checks the extracted project. A successful proof prints `VERIFIED verified_milp: original_exact`. The final archive check only compares files.

### Run a small literal example with Lean Std

```sh
python3 -B milp.py preflight examples/gap/gap.mps -s examples/gap/candidate.sol --gap-percent 0.01 -o demo
cp examples/gap/Derivation.lean examples/gap/proof.md examples/gap/report.md demo/
python3 -B milp.py verify examples/gap/gap.mps -s examples/gap/candidate.sol --gap-percent 0.01 -o demo --package demo.zip
```

## Choose a representation

| Situation | Setting |
|---|---|
| Existing proof that uses named row constants or reduces literal lists | Default literal mode |
| Real profile with many rows, columns or nonzero entries | Add `--compact-real` |
| Nat profile | Default literal mode. The compact flag reports a profile mismatch. |
| Only the solution diagnostics are needed | Use `diagnose`. It writes no model. |

The profile follows the original data and candidate status. Encoding never changes a domain, a value, a bound, the tolerance or the comparison threshold.

- **Nat** uses nonnegative integer columns with integral endpoints where finite, E/L rows with integral coefficients and nonnegative integral right sides, no ranges, nonnegative integral objective coefficients and zero offset.
- **Real** covers other supported models and all tolerance-only cases. Assignments have type `String → ℝ`. Each integer column requires an integer witness. Exact real semantics apply to every competing assignment.

If a literal Real build exhausts memory or stack during `Model.lean`, choose a fresh directory and repeat the command with `--compact-real`. The command prints the profile and encoding before Lean compilation. Keep the flag on every subsequent project command. There is no implicit fallback between representations.

### Use your own files

The example below assumes a large Real instance with a supplied solution, an exact objective target and a new output path. Omit `--compact-real` for literal mode. To request a relative threshold of 0.01%, add `--gap-percent 0.01` to each command. Without a solution omit both `-s` and the gap option to request infeasibility.

```sh
python3 -B milp.py preflight instance.mps.gz -s candidate.sol.gz --compact-real -o work
cp work/Derivation.lean.example work/Derivation.lean
# Complete the proof and write work/proof.md and work/report.md.
python3 -B milp.py check instance.mps.gz -s candidate.sol.gz --compact-real -o work
python3 -B milp.py verify instance.mps.gz -s candidate.sol.gz --compact-real -o work
python3 -B milp.py verify instance.mps.gz -s candidate.sol.gz --compact-real -o work --package certificate.zip
```

For a built Mathlib checkout, append `--mathlib-dir /path/to/mathlib4` on `preflight` and `verify`. The checkout must contain `Mathlib.Data.Real.Basic`, `Mathlib.Data.Rat.Cast.Order`, their dependencies and any additional modules imported by the proof. For a standard Lake project, development checks inside `work` are `lake build Preflight` and `lake build`.

## Commands and options

| Command | Effect |
|---|---|
| `diagnose` | Evaluate the supplied vector using exact Python arithmetic in a fresh directory. |
| `prepare` | Generate a new project and perform the independent Python data audit. No Lean compilation. |
| `preflight` | Generate a fresh project or check an existing one. Build `verified_inputs` from clean sources. No proof file required. |
| `check` | Regenerate immutable files from the original inputs and compare their bytes. No proof is checked. |
| `verify` | Repeat regeneration, copy only the submitted proof into the clean project, compile it and check the dependencies of `verified_milp`. |
| `verify --package FILE.zip` | On success, write a new ZIP with the project, original inputs, harness, audit, verification log, Markdown and reproduction commands. |

Use a new or empty directory for each attempt. Keep the original input paths and all model, solution and target options consistent. Only the verifier needs `--package`. Choose a fresh ZIP path. The verifier checks for nonempty Markdown. Human review remains necessary.

| Option | Default | Meaning |
|---|---|---|
| `--compact-real` | Off | Store the Real model in `Model.lean` and `data/model.tsv`. |
| `--feasibility-tolerance T` or `--feas-tol T` | `1e-6` | Inclusive absolute tolerance per row, bound and integer distance. Use zero for strict feasibility. |
| `--dense` or `--sparse` | Automatic zero fill | Reject omissions or explicitly allow zero fill. The diagnostics list every omission. |
| `--gap-percent G` or `--gap G` | 0 | Objective threshold in percentage units. A value of 0.01 means a fraction of 1/10000. |
| `--marker-upper one/infinity/reject` | `one` | Interpret missing upper bounds inside integer markers under the intended MPS dialect. |
| `--stack-kib N` | 65536 | Lean thread stack in KiB for Lake and direct builds. Repeat an override on every project command. |
| `--mathlib-dir PATH` | Lake | Use a prebuilt Mathlib checkout for Real preflight or verification. |

## Input checks and proof contract

Lean reads the normalized MPS and candidate text independently of the Python loader. In compact mode, `Model.lean` embeds `data/model.tsv` with `include_str` and proves that decoding succeeded. The independent MPS parser in `Reader.lean` never uses that file. In both Real encodings `Inputs.lean` proves the same equality.

```lean
def ModelMatch : Prop := parsed = some (readBack Portable.model)
theorem model_match : ModelMatch := by
  unfold ModelMatch
  native_decide
```

The equality covers the entire ordered model. A digest in the wrapper identifies the payload. The digest alone cannot establish model correspondence. The solution check also compares the original supplied values with the generated sparse lookup.

Read `Statement.lean` for the exact target. Author the following theorem in `Derivation.lean`.

```lean
import Statement

theorem MilpProof.result : MilpGoal.Statement.Obligation := by
  -- Supply the instance-specific proof here.
```

With a supplied solution the obligation is the universal bound. Without one it is `¬ ∃ x : Val, Feasible x`. Compact models retain row and variable names as strings, and omit individual Lean declarations such as `Portable.cap`. To use a row, describe the record and prove its membership by computation. See [the complete example](examples/compact/Derivation.lean). For large models, check many weights in one pass over the data to avoid repeatedly scanning the entire row list.

### Candidate outcomes

Only the original values enter a row activity or the objective. Each finite interval side uses the positive part of its violation. Equality rows use the absolute residual. Integer distance is the distance to the nearest integer, used only for diagnostics and acceptance. An inconsistent objective header produces a warning. The recomputed objective prevails.

| Status | Interpretation |
|---|---|
| `original_exact` | After successful Lean preflight the supplied assignment is exactly feasible. Complete the universal proof for optimality or a certified gap. |
| `tolerance_only` | After successful Lean preflight the assignment passes the tolerance and fails exact checking. A completed proof gives an objective comparison against exact feasible assignments. It establishes no exact primal bound or certified SCIP gap. |
| `rejected` | Generation stops. Inspect `diagnostics.json` when available. A rejected or malformed solution provides no evidence of infeasibility. |

Preflight checks inputs and any generated threshold arithmetic. It proves no universal bound. Confirm a zero exit status and the printed dependencies of `verified_milp` for the complete proof. See [the gap convention](STATEMENTS.md#how-the-global-bound-is-chosen) and the tolerance-boundary example in `examples/rounded`.

### Files to keep together

| File | Role |
|---|---|
| `Model.lean` | Literal model or fixed compact decoder, digest and direction. |
| `data/model.tsv` | Compact mode only. Ordered exact model records, included in regeneration and packaging. |
| `data/model.mps`, `data/candidate.sol` | Normalized MPS and, when supplied, the unchanged named solution. |
| `Reader.lean`, `Inputs.lean` | Independent parsers, full model correspondence and supplied solution checks. |
| `Statement.lean`, `Preflight.lean` | Semantics, target, proof obligation, input checks and threshold arithmetic. |
| `Derivation.lean.example`, `Derivation.lean` | Template and submitted proof. |
| `Certificate.lean` | Assembles `verified_milp` from the source checks and target. |
| `audit.json`, `diagnostics.json` | Original hashes, dimensions, profile, target and exact comparison, plus solution diagnostics when applicable. |

## Supported inputs and trust

The end-to-end reader supports the free whitespace-delimited linear MPS subset in [AUDIT.md](AUDIT.md). Aligned files that tokenize the same way are supported. Fixed-field continuations, whitespace in names, quotes requiring escapes, backslashes, non-ASCII names, names beginning with `$`, `*` or `#`, multiple vectors, duplicate entries, SOS and nonlinear extensions are outside this contract. Use the separate Python fixed-field reader for inspection.

The default direction is minimization. The objective offset is minus the objective RHS. Use `--marker-upper infinity` only for that dialect or `--marker-upper reject` to require explicit upper bounds. Negative UP without an explicit lower-bound convention is refused. Python detects gzip by content, decodes UTF-8, removes a possible BOM and normalizes line endings. The verifier pins the original file hashes and regenerates the normalized texts.

Review the original files, a trusted copy of this harness, the requested settings and all submitted proof code. The verified equalities concern these inputs under the documented dialect. They do not establish a general correctness theorem for MPS. The verifier accepts only `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool` in the final axiom report. `native_decide` trusts the Lean compiler and runtime. Run untrusted Lean sources in isolation with suitable resource limits.

Compact mode reduces the size of the expression Lean must elaborate. Memory still depends on the data, proof, candidate and imported libraries. Large dense candidate tables remain literal in this release. For regression checks use [VALIDATION.md](VALIDATION.md). The [standalone v2 utility](STATEMENTS.md) has a separate proof contract.
