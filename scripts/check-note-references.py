#!/usr/bin/env python3
"""Resolve proof note identifiers to public Lean declarations.

This checks names and source modules. It does not compare mathematical prose
with theorem statements or substitute for the Lean kernel.
"""
from collections import Counter
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
SOURCES = ROOT / 'paper' / 'verified'
INDEX = json.loads((ROOT / 'docs/theorem-inventory.json').read_text(encoding='utf-8'))
THEOREM_COUNTS = Counter(
    (Path(row['source']).stem, row['name'].rsplit('.', 1)[-1]) for row in INDEX
)
THEOREMS = set(THEOREM_COUNTS)


def references(path):
    for number, raw in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
        line = raw.strip()
        if line.startswith(r'\claim{'):
            m = re.fullmatch(r'\\claim\{(\w+)\.(\w+)\}', line)
            if not m:
                raise ValueError(f'{path}:{number}: invalid claim reference')
            yield m[1], m[2]
        elif line.startswith(r'\lean{'):
            m = re.fullmatch(r'\\lean\{(\w+)\}\{(.*)\}', line)
            if not m or not re.fullmatch(r'\\decl\{\w+\}(?:,\s*\\decl\{\w+\})*', m[2]):
                raise ValueError(f'{path}:{number}: invalid module reference')
            for name in re.findall(r'\\decl\{(\w+)\}', m[2]):
                yield m[1], name


def check(path):
    found = set(references(path))
    if not found:
        raise ValueError(f'No Lean references in {path}')
    for key in sorted(found & THEOREMS):
        if THEOREM_COUNTS[key] != 1:
            raise ValueError(f'{path}: ambiguous theorem reference {".".join(key)}')
    definitions = found - THEOREMS
    for module, name in sorted(definitions):
        source = (ROOT / 'TongWorld' / f'{module}.lean').read_text(encoding='utf-8')
        matches = re.findall(rf'^(?:noncomputable )?(?:def|abbrev|structure) {re.escape(name)}\b',
                             source, re.MULTILINE)
        if len(matches) > 1:
            raise ValueError(f'{path}: ambiguous definition reference {module}.{name}')
        if not matches:
            raise ValueError(f'{path}: unknown public declaration {module}.{name}')
    print(f'{path.name}: {len(found & THEOREMS)} theorem references, {len(definitions)} definitions')


if __name__ == '__main__':
    files = sorted(SOURCES.glob('*.tex'))
    if not files:
        raise SystemExit('No proof notes found')
    for source in files:
        check(source)
