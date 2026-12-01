#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/theorem-inventory.py
python3 scripts/theorem-inventory.py --check-source-policy
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lean/Lake is not installed. Install elan and the pinned lean-toolchain.' >&2
  exit 127
fi
python3 scripts/proof-hashes.py --write build/source-before.json \
  --dependency-write build/dependencies-before.json
# Each module is deliberately built in turn: importing the analysis library
# consumes substantial memory, and concurrent elaborators can exhaust laptops
# and standard CI runners. Lake still reuses every completed dependency.
# Materialize the list so discovery errors cannot be hidden by process substitution.
python3 scripts/theorem-inventory.py --modules > build/proof-modules.txt
while IFS= read -r module; do
  lake build "$module"
done < build/proof-modules.txt
lake build TongWorld
lake env lean Audit.lean | tee build/axioms.log
lake env lean scripts/KernelAudit.lean | tee build/kernel-audit.log
if grep -E 'sorryAx|declaration uses.*sorry|^.*error:' build/axioms.log build/kernel-audit.log; then
  echo 'Proof audit failed.' >&2
  exit 1
fi
python3 scripts/proof-hashes.py --verify build/source-before.json --write build/proof-source-hashes.json \
  --dependency-verify build/dependencies-before.json --dependency-write build/dependency-integrity.json
printf '%s\n' 'Lean build and axiom audit passed.'
