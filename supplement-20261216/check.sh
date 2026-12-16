#!/usr/bin/env bash
# Run at the package root after installing Lean, Mathlib, and dependency oleans.
set -euo pipefail
if [[ -z "${DEP_PATH:-}" ]]; then
  DEP_PATH="$(lake env printenv LEAN_PATH)"
fi
builddir="$(mktemp -d)"
trap 'rm -rf -- "$builddir"' EXIT
mkdir -p "$builddir/G12"
export LEAN_PATH="$builddir:$DEP_PATH"
lean --version
while IFS= read -r mod; do
  echo "checking $mod"
  lean -j1 -o "$builddir/$mod.olean" "$mod.lean"
done < order.txt
