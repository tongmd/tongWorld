#!/usr/bin/env bash
# Invoke from the repository root with lake env bash scripts/check-selection.sh.
set -euo pipefail
out="$PWD/build/selection"
mkdir -p "$out/Selection"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for file in Finite Types Rate Sharp Ball OneBit Transcript; do
  lean -DwarningAsError=true -o "$out/Selection/$file.olean" "Selection/$file.lean"
done
lean -DwarningAsError=true Selection/Audit.lean | tee "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
from pathlib import Path
import re, sys
expected = set(re.findall(r"^#print axioms (\S+)", Path("Selection/Audit.lean").read_text(), re.M))
observed = set()
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text()):
    extra = set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"{name} depends on {extra}")
    observed.add(name)
if not expected or observed != expected:
    raise SystemExit(f"Unexpected audit results for {expected ^ observed}")
print(f"Checked dependencies of {len(observed)} declarations.")
PY
