# Release notes

## v4.5

- Fixed a failure of `Source.solution_match` when a named solution lists nonzero entries in a different order from the MPS columns. The generator now iterates over MPS columns and looks up each supplied value by name. Lean already uses that order.
- The original named solution retains its order and numeric spellings in the normalized input. Zero handling, duplicate and unknown name checks, the independent Lean comparison, tolerances, proof goals and axiom policy are unchanged.
- Added regression tests for all three representations. Regenerate affected projects in a fresh directory using the original inputs. Use the matching harness version to reproduce older certificates.

## v4.4

- The source archive distributed as `milp_lean_harness_v4.3.zip` identified itself as `v4.2+frbv.1`. This release aligns the CLI, build banner, certificate README, verification log and current documentation with `milp_lean_harness_v4.4.zip`.
- The bundled system prompt links to the v4.4 archive, uses it in the extraction command and checks the installed version. A regression test checks release references against the CLI version.
- The Python and Lean input readers, candidate acceptance rules, mathematical statements, verification logic and Lean 4.19.0 toolchain are unchanged. This includes the optional numeric fields on named `FR` and `BV` cards and the existing single objective header rule.

## v4.2+frbv.1 (local patch)

- Both readers check an optional fourth numeric field on named `FR` and `BV` cards, then apply the usual domain without using the field as an endpoint. Only exact `FR` zero and `BV` one are accepted. Other bound types retain their existing syntax.
- Added regression tests for both readers, fixed-field inspection, exact decimal comparisons, invalid fields and conflicting bounds. The CLI and verification banner identify this patch.
- Regenerate projects with the patched harness. Its `Reader.lean` differs from stock v4.2. Model comparison, acceptance tolerances, proof obligations and the axiom policy are unchanged.

## v4.2

- Added `--compact-real` for large Real-profile projects. Python writes ordered objective, column and row data to `data/model.tsv`. Lean embeds the file, checks decoding and builds the existing `Portable.MILP` value.
- The independent audit reader accepts the fixed compact wrapper and its payload. The Python audit checks the digest and all model fields. Lean still compares the full decoded model against an independent parse of the MPS. Regeneration and packaging cover both files.
- Added `--version`, versioned certificate logs, explicit representation labels, the `examples/compact` proof, `verify_compact.sh`, and regression tests for round trips and invalid inputs.
- The default literal encoding, profile selection, exact arithmetic, candidate policy, gap formula, proof obligation and allowed axiom set are unchanged from v4.1. No solver or third-party Python package is required.

### Migration

Use the default if your proof refers to generated row declarations. For compact mode use a new project directory and repeat `--compact-real` on each project command. Select rows by their original string names or use exact records with checked membership. Keep `Model.lean` and `data/model.tsv` together. The Nat profile keeps its literal representation. For an earlier certificate, use the exact harness and flags recorded with that certificate.

Compact mode targets model elaboration. It does not change the sparse candidate lookup or remove memory limits from proof computation.
