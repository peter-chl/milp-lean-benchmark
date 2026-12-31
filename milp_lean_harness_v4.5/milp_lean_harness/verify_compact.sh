#!/usr/bin/env bash
# Run from anywhere. Pass a fresh output directory and optionally a built Mathlib checkout.
set -euo pipefail
if (( $# < 1 || $# > 2 )); then
  echo "Usage: bash verify_compact.sh NEW_DIRECTORY [MATHLIB_DIR]" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")" && pwd)
dest=$1
if [[ -e $dest || -L $dest ]]; then
  echo "Choose a new directory for the example." >&2
  exit 2
fi
mkdir -p -- "$dest"
dest=$(cd "$dest" && pwd)
libs=()
if (( $# == 2 )); then
  libs=(--mathlib-dir "$(cd "$2" && pwd)")
fi
example="$root/examples/compact"
harness=(python3 -B "$root/milp.py")
args=("$example/compact.mps" -s "$example/candidate.sol" --compact-real -o "$dest/work")
"${harness[@]}" preflight "${args[@]}" "${libs[@]}"
cp "$example"/{Derivation.lean,proof.md,report.md} "$dest/work/"
"${harness[@]}" check "${args[@]}"
"${harness[@]}" verify "${args[@]}" "${libs[@]}" --package "$dest/compact.zip"
python3 -m zipfile -t "$dest/compact.zip"
python3 -m zipfile -e "$dest/compact.zip" "$dest/unpacked"
cd "$dest/unpacked/certificate"
"${harness[@]}" check original/model.mps -s original/candidate.sol --compact-real -o .
