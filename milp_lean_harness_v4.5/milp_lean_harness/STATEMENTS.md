# Standalone v2 statements for existing models

For the current v4.5 proof and packaging contract use [milp.py](README.md). The standalone utility below has a separate strict-feasibility contract. A compact Real model also requires its adjacent `data/model.tsv`. Only the end-to-end harness generates and verifies the independent input correspondence proofs.

Put this harness in `audit/` beside a supported standalone `Model.lean`. Run the independent model audit first. Keep the generated file alongside the model so `import Model` resolves to that module. The commands below show three alternative goals.

```sh
python3 audit/audit.py instance.mps.gz Model.lean

# Supplied solution, exact optimality
python3 audit/generate_statement.py Model.lean -s candidate.sol -o Optimal.lean

# Supplied solution, at most 0.01% relative gap
python3 audit/generate_statement.py Model.lean -s candidate.sol --gap-percent 0.01 -o Gap.lean

# No supplied solution, infeasibility
python3 audit/generate_statement.py Model.lean -o Infeasible.lean
```

Without `-o`, the output is `Statement.lean` next to the model. The stem must start with an uppercase ASCII letter and contain only ASCII letters, digits and underscores. Use `--force` to replace a different generated file. Keep handwritten proofs in a separate module.

## Reading the statement

| Input | Lean proposition to prove |
|---|---|
| No solution argument | No assignment satisfies all rows and bounds with the specified domains. |
| Solution with gap omitted or zero | The named assignment is feasible, attains the stated value and is at least as good as every feasible assignment. |
| Solution and positive tolerance | The named assignment is feasible, attains the stated value, a global bound holds and the gap arithmetic meets the tolerance. |

The generator writes `def Target : Prop` in namespace `MilpGoal.<file stem>`. It introduces no axiom or proof placeholder. With a solution, `DualBound` is a universal objective inequality against every feasible assignment. The target also checks the optimization direction. With no solution the target is exactly

```lean
def Target : Prop := ¬ ∃ x : Val, Feasible x
```

Omitting a solution requests an infeasibility proof. It supplies no evidence that the model is infeasible. An absent file passed explicitly with `-s` causes an error. Gap options and `--sparse` require a solution.

Use a separate proof module importing the generated statement. For example, after defining your proof in `Proof.lean`, the following additional file would fail to compile if the theorem had the wrong type.

```lean
import Proof
example : MilpGoal.Gap.Target := meets_gap
#print axioms meets_gap
```

This uses the theorem from `examples/gap/Proof.lean`. Adapt the theorem name to your own project and inspect its dependencies. A successful build of only the generated definition establishes that the proposition is well typed. To establish the claim you must also prove the target, review the dependencies and verify correspondence with the input data.

## How the global bound is chosen

The options `--gap-percent` and `--gap` both take percentages. Each of `0.01`, `0.01%` and `1e-2` denotes $g=1/10000$. The generator uses exact fractions. Negative tolerances are rejected.

Let $P$ be the objective recomputed on the supplied vector and set $t=1+g$. The target chooses the weakest bound $D$ on the appropriate side of $P$ compatible with the tolerance.

| Objective | $P>0$ | $P=0$ | $P<0$ | Obligation for each feasible $x$ |
|---|---:|---:|---:|---|
| Minimize | $P/t$ | 0 | $Pt$ | $D\le f(x)$ |
| Maximize | $Pt$ | 0 | $P/t$ | $f(x)\le D$ |

For $P\ne0$ a finite gap requires $PD>0$. The relative gap then equals $\max(|P|,|D|)/\min(|P|,|D|)-1$. Requiring this quantity to be at most $g$ gives $|P|/t\le |D|\le t|P|$. For minimization, feasibility requires $D\le P$, so choose the smallest allowed value. For maximization, choose the largest allowed value because $P\le D$. For $P=0$, only $D=0$ gives a finite gap.

The target uses this **fixed threshold**. With nonzero $P$ its ratio equals $g$ even if a stronger bound is available. A proof of a stronger bound implies the requested universal inequality by transitivity. The equality check in `GapWithin` applies to the threshold, never to the unknown optimum. The code checks the absolute gap and the exact finite ratio, including the tolerance inequality, by clearing positive denominators. The both-zero branch gives zero. When both objective values are nonnegative and $D=n/k$ with $k>0$, it uses $a=kP$, $b=n$ and $|a-b|=\max(a,b)-\min(a,b)$, avoiding truncated natural-number division.

For example, minimizing with $P=302$ at 0.01% requires $10001 f(x)\ge3020000$. When $f(x)$ is integer valued this already implies $f(x)\ge302$, since $301\cdot10001=3010301<3020000$.

## Inputs and safeguards

- Python 3.10+ and its standard library suffice for generation. Use a supported source contract in [AUDIT.md](AUDIT.md). Arbitrary Lean programs and older split layouts require conversion to a supported standalone model for generation.
- `solution_io.py` accepts plain or gzipped text, one case-sensitive column name and exact value per line. Integers, finite decimals, scientific notation and fractions are supported. Optional headers include `=obj= 302` and `objective value: 302`. The header must agree exactly. Sparse vectors require `--sparse` to interpret omitted columns as zero. Only nonzero values appear in the generated lookup table.
- The Python preflight rejects unknown or repeated names, missing entries in dense mode, violated bounds, fractional integer values and violated rows. No tolerance or optimization solver is used. The Lean goal still requires feasibility and the exact objective.
- The named integer profile reuses `Cert.Feasible` and `Cert.model.obj` from the audited model. The mixed profile imports `Mathlib.Data.Real.Basic` and uses `templates/real_semantics.txt` to quantify over real assignments, requiring an integer witness on each integral column. It checks bounds, signed ranges, rows and the objective offset. Review these semantics alongside the model.
- Add `--check` to the same command in CI. The script regenerates in memory and compares all output bytes, including the model source digest. A changed target or missing output fails with exit code 2. Equivalent numeric spellings and reordering of solution records can give the same vector. The digest is an audit aid. For formal input correspondence, separately prove that the model and vector agree with the original parsed records, as in the 30n20b8 project.

## Reproduce the examples

Run from the directory containing this guide.

```sh
python3 -B -m unittest discover -v
bash verify_examples.sh
```

The second command uses Bash and Lean 4.19.0. It audits both models, checks the generated targets and rebuilds their proofs in temporary directories. The examples use `native_decide`, which trusts the Lean compiler and runtime.

- **Infeasibility.** In `examples/infeasible`, row `demand` requires $x=2$ while the bound requires $x\le1$. Substitution yields $2\le1$, a contradiction.
- **Exact tolerance boundary.** In `examples/gap`, row `balance` requires $x+y=10001$. The bound $y\le1$ implies $x=10001-y\ge10000$. Both $(10001,0)$ and $(10000,1)$ meet the equality and all bounds. Minimizing $x$ gives a strict improvement of 1, with relative gap $1/10000$. Lean proves the generated goal and the strict improvement separately.
- **Mixed maximization.** `examples/mixed` supplies an MPS, a model, a candidate and two generated targets. For type checking, copy the three Lean files to the root of a Lean 4.19.0 project with Mathlib v4.19.0 and run the commands below. No optimality proof is supplied for this example.

```sh
lake env lean -o Model.olean Model.lean
LEAN_PATH="$PWD" lake env lean Optimal.lean
LEAN_PATH="$PWD" lake env lean Gap.lean
```
