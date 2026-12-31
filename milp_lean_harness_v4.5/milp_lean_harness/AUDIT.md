# Independent model audit and standalone utilities

This harness performs a separate, exact data audit. It takes two sources, builds one named matrix from each, and compares all fields. It uses the Python standard library only. Python 3.10+ is recommended. The release tests use Python 3.12. Run the examples in this directory. Windows users can substitute `py -3` for `python3`.

## Standalone statement utility (v2 interface)

See [STATEMENTS.md](STATEMENTS.md) for the exact mathematical contract and verification instructions. Run from this directory.

```sh
python3 generate_statement.py examples/mixed/Model.lean -s examples/mixed/candidate.sol -o examples/mixed/Optimal.lean
python3 generate_statement.py examples/mixed/Model.lean -s examples/mixed/candidate.sol --gap-percent 0.01 -o examples/mixed/Gap.lean
python3 generate_statement.py examples/infeasible/Model.lean -o examples/infeasible/Infeasible.lean
python3 -B -m unittest discover -v
bash verify_examples.sh
```

The final command needs Lean 4.19.0. It checks two self-contained proofs using Lean Std. The mixed example requires Mathlib for its generated statements. The Python code has no third-party dependencies.

## Audit the model

```sh
python3 audit.py examples/mixed/mixed.mps examples/mixed/Model.lean --out results
python3 -B test_audit.py
```

For another project, copy this entire directory, including `templates/`. Point the two arguments at its sources. For the original four-file named-rows project, give the directory containing the Lean files as the second argument. A standalone source can be passed directly as a file.

```sh
python3 audit.py path/to/instance.mps.gz path/to/Model.lean --out results
```

Exit codes are 0 for MATCH, 1 for DIFFERENT and 2 for invalid or unsupported input. Use a dedicated output directory for each run. Without `--out`, the harness works in a temporary directory. A retained run writes `mps.json`, `lean.json` and `comparison.json`. Check the process status and the report before using retained models. The report records an incomplete or failed extraction if a stage fails. An earlier JSON file can remain on disk in that case.

## Run each step independently

```sh
python3 read_mps.py examples/mixed/mixed.mps -o mps.json
python3 read_lean.py examples/mixed/Model.lean -o lean.json
python3 compare_models.py mps.json lean.json --report comparison.json
```

Both readers accept `-o model.json.gz` for compressed output. The comparator also accepts compressed files. It compares parsed structures field by field. SHA-256 is reported for convenient identification. By default 25 differences are printed and recorded. `--limit 100` raises that number. The count covers all differences, treating an extra or missing subtree as one difference. A scalar mismatch looks like

```json
{"kind":"changed","path":["rows","balance","coefficients","flow"],"left":"1","right":"2"}
```

The MPS and Lean readers are separate processes. They share JSON validation, file handling and reporting in `model_io.py`. The Lean reader never calls the MPS reader, launches Lean, reads an MPS file or evaluates project code. The comparator reads only the two JSON documents.

## Exact comparison contract

The JSON schema is `named-milp/v1`. Each rational is a reduced string, e.g. `"0"`, `"-7"` or `"1/10"`. In a lower or upper bound, JSON null means unbounded in that direction. Binary variables are integers with bounds [0,1]. Names are exact and case sensitive. The following example shows every field.

```json
{
  "schema": "named-milp/v1",
  "objective": {"name": "COST", "sense": "min", "offset": "1/4", "coefficients": {"x": "-2"}},
  "variables": {"x": {"type": "integer", "lower": "0", "upper": null}},
  "rows": {"c1": {"sense": "L", "rhs": "7", "range": null, "coefficients": {"x": "1/2"}}}
}
```

The comparison includes all variables, types, effective lower and upper bounds, objective name, direction, offset, objective coefficients, row names, row senses, RHS, signed ranges and matrix coefficients. Rows retain the original MPS E/L/G sense and signed RANGES value. For RHS b and range r, L gives [b−|r|,b], G gives [b,b+|r|], E gives [min(b,b+r),max(b,b+r)]. Absent range is null. Absent RHS is 0. Absent sparse coefficients mean zero mathematically. An explicitly stored zero is distinguished from an absent entry during the audit. Multiple identical JSON keys and duplicate coefficient entries are rejected.

The comparison disregards card order, textual number spellings, model title, marker labels, vector labels and the syntax used to encode an effective bound. A scaled constraint, renamed row or reordered sign convention with an equivalent feasible set can produce DIFFERENT. For 30n20b8 the Lean theorem `mps_correspondence` separately checks input cards and their multiplicities. Proof checking, assignment feasibility and optimality remain responsibilities of the Lean project.

## MPS reader profile

The harness permits the named bound cards `FR set column [0]` and `BV set column [1]`. Brackets indicate an optional field. Both parsers check the numeric value exactly, including decimal and scientific notation. The field never supplies an endpoint. `FR` clears both endpoints and `BV` supplies integer bounds [0,1]. Integer markers retain their existing meaning. A free-field card with three tokens retains its original interpretation as kind, set and column. Use an explicit set name for the four-token form.

- Free whitespace-separated format by default, including aligned files whose names contain no spaces. Use `--format fixed` for classic fixed-field records, including embedded spaces, blank column continuation and blank RHS or bound-set fields. Supply the format explicitly when whitespace is significant.
- Plain or gzip-compressed input, NAME, optional OBJSENSE and OBJNAME, ROWS, COLUMNS, optional RHS/RANGES/BOUNDS and ENDATA. One objective N row, E/L/G constraints, one set per vector section. One or two coefficient pairs per data line. Columns are contiguous. Integer markers can occur in multiple balanced blocks. Full-line asterisk comments and whitespace-delimited dollar comments are supported.
- Signed integers, finite decimals and E/D scientific notation are parsed as exact fractions. MIN is the default. For an objective RHS of b the additive offset is −b. Bounds include LO, UP, FX, FR, MI, PL, BV, LI and UI. Ordinary variables start continuous with bounds [0,+∞). INTORG columns default to [0,1] unless overridden. Use `--marker-upper infinity` for a dialect that leaves the implicit upper bound infinite or `--marker-upper reject` to require explicit upper bounds for marked columns. A negative UP/UI alone is refused unless an explicit lower bound or MI resolves the convention.
- The supported subset excludes multiple objectives or vector sets, nonlinear or quadratic sections, SOS, indicators, semi-continuous and semi-integer domains, duplicate entries, and some vendor-specific extensions. Avoid guessing at an unsupported dialect. Extend the reader and add a regression case before relying on a new feature. The parsers use memory proportional to the model and JSON documents.

Reference for conventions used in the parser, including integer markers and the objective offset — [MPS format reference](https://docs.gurobi.com/projects/optimizer/en/current/reference/fileformats/modelformats.html).

## Lean source contract for future projects

Keep proof logic and MPS loading outside `Model.lean`. The reader recognizes the two literal formats below and the compact Real format described in the next section. It checks the generic type/semantics preamble against the corresponding reviewed file in `templates/` and reads the subsequent declarations. Preserve that preamble including whitespace. Treat the templates as part of the versioned audit code. Keep your own reviewed copy of the harness for independent use.

1. **Named integer profile.** Copy `templates/named_core.txt` to the start of Model.lean. This includes the feasibility semantics for nonnegative integer columns. Follow it with one Form, literal MatrixRow declarations, the explicit `rows` list, the `bounds` block, a Matrix constructor and the Feasible abbreviation. See the minimal example below. This profile supports E/L constraints, nonnegative RHS, nonnegative objective coefficients, zero offset, and nonnegative integral bounds. Negative matrix terms are stored as positive magnitudes in the second term list. The long form `terms` contains coefficient then name separated by one space, one pair per line.
2. **Portable mixed profile.** Start with `examples/mixed/Model.lean`. Keep the prefix in `templates/portable_core.txt`. Declare each Row and assemble the `model : MILP` record. Each scalar pair is (signed numerator, positive denominator). Each variable explicitly declares .integer or .continuous and optional endpoints. The fourth field of Row is an optional signed range. This template defines exact model data. The generator includes feasibility and objective definitions from `templates/real_semantics.txt` on this record. The mixed example demonstrates data comparison and type-checked real-valued statements. It includes no proof of those statements.

For the first profile, append this example to the template to create a complete model.

```lean
def Obj : Form := [("x", 1)]
def c1 : MatrixRow := ⟨"c1", .le, [("x", 2)], [("y", 1)], 4⟩
def rows : List MatrixRow := [c1]
def bounds : List Limit := limits "
UP x 10
FX y 2
"
def model : Matrix := ⟨true, "Obj", Obj, rows, bounds⟩
abbrev Feasible := model.ok
end Cert
```

Both literal formats require declarations with unescaped names, explicit row references and no trailing executable code. The reader rejects unsupported syntax, undefined or omitted row references, duplicate names and unrecognized preambles. Ordinary ASCII Lean identifiers and quoted identifiers such as `«my-row»` are supported. The static reader does not type-check Lean. Type-check each model and run the full project separately. For a project using arbitrary Lean functions to generate constraints, supply a new independently reviewed reader or an exporter of the actual model record into this schema. The existing comparator can then be reused.

## Compact Real contract in v4.5

Use `milp.py prepare ... --compact-real` to generate a Real project. Pass its `Model.lean` file or the project directory to `read_lean.py` and `audit.py`. Keep the adjacent `data/model.tsv` file. The reader checks the reviewed prefix from `templates/portable_core.txt` and `templates/compact_real.txt`, then accepts only the digest comment, literal direction and fixed assembly declaration. It independently reconstructs the model from the wrapper and TSV without running Lean or consulting an MPS.

The encoding name is `compact-real-v1`. The wrapper contains the literal `.min` or `.max` tag and the SHA-256 of the TSV bytes. The same digest is recorded in `audit.json` as `payload_sha256`. Numeric values use canonical integers or reduced fractions with positive denominators. Only optional numeric fields use `_` for absence. Names use the generator's original printable ASCII subset. Variables, rows and terms preserve MPS order, including stored zeros. The TSV has tabs between fields and LF between records with no terminal LF.

| Record | Fixed fields in order | Remaining fields |
|---|---|---|
| O, exactly once and first | O, objective name, offset | Zero or more pairs of variable name and coefficient |
| V, before all R records | V, variable name, integer or continuous, lower, upper | None |
| R | R, row name, E/L/G, right side, signed range | Zero or more pairs of variable name and coefficient |

The Python reconstruction rejects duplicate terms, duplicate rows or columns, missing references, invalid numbers, malformed records and inconsistent digests. The fresh verifier regenerates the complete files from the original inputs. In Lean, `Portable.Compact.decoded_ok` proves that decoding succeeded. The model is extracted using that proof. `Source.model_match` then compares all fields to the independent Lean MPS parse including order. The checksum does not stand in for either comparison. The code in `Derivation.lean` cannot select the input encoding or replace the generated project.

Example from the release directory

```sh
python3 -B milp.py prepare examples/compact/compact.mps -s examples/compact/candidate.sol --compact-real -o inspect
python3 -B audit.py examples/compact/compact.mps inspect/Model.lean
```

## Regression checks

`test_audit.py` covers mixed domains, rational and scientific notation, a negative objective RHS, a signed range, fixed field continuation, gzip, implicit bounds, changed matrix entries, duplicate keys, altered semantics, dropped rows and unsupported MPS features. The supplied mixed example should compile with `lean examples/mixed/Model.lean` when Lean 4.19.0 is available. The Python checks run without Lean.
