#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
export MATHLIB_NO_CACHE_ON_UPDATE=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
cd verify
lake build Green Seventh
cd ../formal
python3 bootstrap.py
(
  cd mathlib4-4.30.0
  lake --packages=overrides.json exe cache --repo=leanprover-community/mathlib4 get $(cat ../imports.txt)
)
lake update
lake build G12
lake env lean Audit.lean
