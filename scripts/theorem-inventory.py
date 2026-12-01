#!/usr/bin/env python3
"""Check module and public-theorem coverage for the project's declaration style.

This is a source inventory, not a Lean parser or proof checker. The separate
kernel audit traverses every safe project declaration, including private,
generated and proof-valued definitions. Unsupported quoted declaration names
and unclosed lexical constructs fail closed here.
"""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def source_files():
    """Discover nested modules, excluding hidden directories and sidecars."""
    base = ROOT / "TongWorld"
    paths = []
    for path in base.rglob("*.lean"):
        parts = path.relative_to(base).parts
        if any(part.startswith(".") for part in parts):
            continue
        if any("." in part for part in path.relative_to(ROOT).with_suffix("").parts):
            raise SystemExit(f"Ambiguous module path (use subdirectories): {path}")
        paths.append(path)
    return sorted(paths)


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def strip_comments_and_literals(text, path):
    """Preserve offsets/newlines while masking nested comments and literals."""
    result = list(text)
    pos, depth = 0, 0

    def mask(start, stop):
        for i in range(start, stop):
            if result[i] not in "\r\n":
                result[i] = " "

    while pos < len(text):
        if depth:
            if text.startswith("/-", pos):
                depth += 1
                mask(pos, pos + 2)
                pos += 2
            elif text.startswith("-/", pos):
                depth -= 1
                mask(pos, pos + 2)
                pos += 2
            else:
                mask(pos, pos + 1)
                pos += 1
            continue
        if text.startswith("/-", pos):
            depth = 1
            mask(pos, pos + 2)
            pos += 2
            continue
        if text.startswith("--", pos):
            stop = text.find("\n", pos)
            stop = len(text) if stop < 0 else stop
            mask(pos, stop)
            pos = stop
            continue
        # Lean raw strings r"..." and r#"..."# have no escape processing.
        raw = re.match(r'r(#+)?"', text[pos:]) if text[pos] == "r" else None
        if raw and (pos == 0 or not (text[pos - 1].isalnum() or text[pos - 1] in "_'")):
            closing = '"' + (raw[1] or "")
            stop = text.find(closing, pos + raw.end())
            if stop < 0:
                raise SystemExit(f"Unterminated raw string in {path}")
            stop += len(closing)
            mask(pos, stop)
            pos = stop
            continue
        if text[pos] == '"':
            stop = pos + 1
            while stop < len(text):
                if text[stop] == "\\":
                    stop += 2
                elif text[stop] == '"':
                    stop += 1
                    break
                else:
                    stop += 1
            else:
                raise SystemExit(f"Unterminated string in {path}")
            mask(pos, min(stop, len(text)))
            pos = stop
            continue
        # A prime in an identifier is not a character literal.
        char = re.match(r"'(?:\\(?:u\{[^}]+\}|u[0-9A-Fa-f]{4}|x[0-9A-Fa-f]{2}|.)|[^'\\\n])'", text[pos:]) if text[pos] == "'" else None
        if char:
            mask(pos, pos + char.end())
            pos += char.end()
            continue
        if text[pos] == "«":
            stop = text.find("»", pos + 1)
            if stop < 0:
                raise SystemExit(f"Unterminated quoted identifier in {path}")
            # Preserve identifiers for header validation, without treating
            # delimiters inside them as comments or strings.
            pos = stop + 1
            continue
        pos += 1
    if depth:
        raise SystemExit(f"Unterminated block comment in {path}")
    return "".join(result)


def check_source_policy():
    forbidden = re.compile(r"(?<![\w'])(sorry|admit)(?![\w'])")
    declaration = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(axiom|constant|unsafe)(?![\w'])")
    for path in source_files() + [ROOT / "TongWorld.lean"]:
        clean = strip_comments_and_literals(path.read_text(encoding="utf-8"), path)
        match = forbidden.search(clean) or declaration.search(clean)
        if match:
            line = clean.count("\n", 0, match.start()) + 1
            raise SystemExit(f"Forbidden proof placeholder/declaration {match[1]} in {path}:{line}")
        if "debug.skipKernelTC" in clean:
            raise SystemExit(f"Disabling kernel checking is forbidden in {path}")


def inventory():
    records = []
    # Whitespace after the keyword/name may include a line break. Attributes
    # may precede the header on the same line or on separate lines.
    header = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*"
        r"(?P<modifiers>(?:(?:private|protected|noncomputable)[ \t]+)*)"
        r"(?:theorem|lemma)\s+(?P<name>[^\s:]+)")
    for path in source_files():
        clean = strip_comments_and_literals(path.read_text(encoding="utf-8"), path)
        headers = {}
        for match in header.finditer(clean):
            name = match["name"]
            if any(c in name for c in "«»(){}[]:="):
                raise SystemExit(f"Unsupported theorem name/header in {path}: {name}")
            # Locate the keyword, not a preceding multiline attribute.
            keyword = re.search(r"\b(?:theorem|lemma)\b", match[0])
            number = clean.count("\n", 0, match.start() + keyword.start()) + 1
            headers[number] = (name, "private" in match["modifiers"].split())
        scopes = []
        for number, line in enumerate(clean.splitlines(), 1):
            line = line.strip()
            namespace_match = re.fullmatch(r"namespace (\S+)", line)
            section_match = re.fullmatch(r"(?:noncomputable )?section(?: (\S+))?", line)
            end_match = re.fullmatch(r"end(?: (\S+))?", line)
            if namespace_match:
                name = namespace_match[1]
                if any(c in name for c in "«»"):
                    raise SystemExit(f"Unsupported quoted namespace in {path}:{number}")
                current = next((scope[2] for scope in reversed(scopes) if scope[0] == "namespace"), "")
                full = name[7:] if name.startswith("_root_.") else ".".join(filter(None, (current, name)))
                scopes.append(("namespace", name, full))
            elif section_match:
                scopes.append(("section", section_match[1], None))
            elif end_match:
                if not scopes:
                    raise SystemExit(f"Unmatched end in {path}:{number}")
                if end_match[1] is not None and scopes[-1][1] != end_match[1]:
                    raise SystemExit(f"Mismatched scope in {path}:{number}")
                scopes.pop()
            elif number in headers:
                name, private = headers[number]
                if not private:
                    namespace = next((scope[2] for scope in reversed(scopes) if scope[0] == "namespace"), "")
                    full = name[7:] if name.startswith("_root_.") else ".".join(filter(None, (namespace, name)))
                    records.append({"name": full, "source": str(path.relative_to(ROOT)), "line": number})
            elif re.match(r"(?:@\[.*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\b", line):
                raise SystemExit(f"Unsupported theorem header in {path}:{number}")
        # Lean permits sections/namespaces to extend to the end of a file.
    names = [item["name"] for item in records]
    if len(set(names)) != len(names):
        raise SystemExit("Duplicate public theorem names in source inventory")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate explicit Audit.lean and JSON inventory")
    parser.add_argument("--modules", action="store_true", help="print discovered dotted module names")
    parser.add_argument("--check-source-policy", action="store_true", help="reject placeholders and unsafe authored declarations")
    args = parser.parse_args()
    if args.modules:
        print("\n".join(module_name(path) for path in source_files()))
        return
    if args.check_source_policy:
        check_source_policy()
        print("Source policy: no proof placeholders, authored axioms or unsafe declarations")
        return
    records = inventory()
    audit = "import TongWorld\n\n/-! Transitive axiom audit of every public theorem.\nGenerated by scripts/theorem-inventory.py --write. -/\n\n"
    audit += "".join(f"#print axioms {row['name']}\n" for row in records)
    data = json.dumps(records, indent=2, ensure_ascii=False) + "\n"
    files = [(ROOT / "Audit.lean", audit), (ROOT / "docs/theorem-inventory.json", data)]
    if args.write:
        for path, content in files:
            path.write_text(content, encoding="utf-8")
    for path, content in files:
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            raise SystemExit(f"Stale or incomplete {path.name}; run scripts/theorem-inventory.py --write")
    modules = {module_name(path) for path in source_files()}
    imports = set(re.findall(r"^import (TongWorld\.\S+)$", (ROOT / "TongWorld.lean").read_text(encoding="utf-8"), re.M))
    if modules != imports:
        raise SystemExit(f"Root import mismatch: missing={sorted(modules-imports)}, extra={sorted(imports-modules)}")
    print(f"Inventory complete: {len(records)} public theorems in {len(modules)} modules")


if __name__ == "__main__":
    main()
