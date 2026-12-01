#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/theorem-inventory.py
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lean/Lake is not installed. Install elan and the pinned lean-toolchain.' >&2
  exit 127
fi
if grep -En '^[[:space:]]*(axiom|constant|unsafe)[[:space:]]|(^|[[:space:]])(sorry|admit)([[:space:]]|$)' TongWorld/*.lean; then
  echo 'Forbidden proof placeholder or unreviewed declaration.' >&2
  exit 1
fi
lake build
mkdir -p build
lake env lean Audit.lean | tee build/axioms.log
if grep -E 'sorryAx|declaration uses.*sorry|^.*error:' build/axioms.log; then
  echo 'Proof audit failed.' >&2
  exit 1
fi
printf '%s\n' 'Lean build and axiom audit passed.'
