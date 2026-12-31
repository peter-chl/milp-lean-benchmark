# MILP proofs in Lean 4

This repository contains machine-checked proofs for mixed-integer linear programs from [MIPLIB](https://miplib.zib.de/). You can verify existing proofs without a coding agent or an optimization solver.

## Verify existing proofs

Install [Git](https://git-scm.com/downloads), [Python 3.10+](https://www.python.org/downloads/) and [Elan](https://github.com/leanprover/elan#installation), then run these commands in a Bash terminal.

```bash
git clone https://github.com/peter-chl/milp-lean-benchmark.git
cd milp-lean-benchmark
elan toolchain install leanprover/lean4:v4.19.0
```

Lake downloads Mathlib v4.19.0 as needed. To reuse a built checkout across proofs, first run `export MATHLIB_DIR=/path/to/mathlib4` with its actual path.

```bash
python3 verify_all.py --list           # List available instances
python3 verify_one.py brazil3          # Verify one proof
python3 verify_all.py                  # Verify all proofs
```

The scripts download the original inputs, rebuild each Lean project and save logs and `summary.json` under `verification-results/`. Look for `VERIFIED` and read the goal in the summary. A verified goal may establish optimality, a gap bound, infeasibility or an objective comparison for a solution accepted only within tolerance.

## Generate a proof for a new instance

We give a coding agent the original problem files, the verification harness and a common prompt. To repeat the process, first package the [harness](milp_lean_harness_v4.5/milp_lean_harness/) from the repository root.

```bash
(cd milp_lean_harness_v4.5 && python3 -m zipfile -c "$HOME/milp_lean_harness_v4.5.zip" milp_lean_harness)
```

Start a fresh session with a coding agent that can run Python and Lean. Attach these files.

- The original `.mps` or `.mps.gz` model.
- The matching `.sol` or `.sol.gz` solution for a feasible instance. Omit it only when asking for a proof of infeasibility.
- `milp_lean_harness_v4.5.zip`, created in your home directory above.

Paste the full text of [SYSTEM_PROMPT_v4.5.md](SYSTEM_PROMPT_v4.5.md) as the instructions. The agent will attempt to derive the proof, check it in Lean and return a verified `certificate.zip` if successful.

## Add the proof to the benchmark

Keep `certificate.zip` private because it contains the original inputs. Replace `NAME`, the certificate path and both URLs below with the instance name and the exact files used. Omit `--solution-url` for infeasibility.

```bash
python3 export_instance.py NAME /path/to/certificate.zip \
  --mps-url https://example.org/NAME.mps.gz \
  --solution-url https://example.org/NAME.sol.gz
python3 verify_one.py NAME
```

After verification succeeds, publish only `Derivation.lean`, `audit.json` and `sources.json` from `instances/NAME/`. The next batch run will find the new proof automatically.
