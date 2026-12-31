#!/usr/bin/env bash
# Check both Lean Std examples from source, ignoring existing build products.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for example in infeasible gap; do
  dir=examples/$example
  python3 -B audit.py "$dir/$example.mps" "$dir/Model.lean"
  target=Infeasible
  opts=()
  if [[ "$example" == gap ]]; then
    target=Gap
    opts=(-s "$dir/candidate.sol" --gap-percent 0.01)
  fi
  python3 -B generate_statement.py "$dir/Model.lean" "${opts[@]}" -o "$dir/$target.lean" --check
  mkdir "$work/$example"
  cp "$dir/"*.lean "$work/$example/"
  (
    cd "$work/$example"
    export LEAN_PATH="$PWD"
    lean -o Model.olean Model.lean
    lean -o "$target.olean" "$target.lean"
    lean Proof.lean
  )
done
