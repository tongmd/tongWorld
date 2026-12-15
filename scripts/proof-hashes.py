#!/usr/bin/env python3
"""Record project inputs and verify the actual pinned dependency checkouts.

Before/after equality detects persistent source changes. This is a build
provenance guard under the normal trusted compiler/cache model, not an isolated
filesystem or a replacement for Lean's kernel.
"""
import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def inventory_module():
    spec = importlib.util.spec_from_file_location("tongworld_inventory", ROOT / "scripts/theorem-inventory.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def snapshot():
    paths = inventory_module().source_files()
    paths += [ROOT / p for p in (
        'TongWorld.lean', 'Audit.lean', 'lean-toolchain', 'lakefile.toml',
        'lake-manifest.json', 'scripts/KernelAudit.lean', 'scripts/PublicAudit.lean', 'scripts/check-lean.sh',
        'scripts/theorem-inventory.py', 'scripts/proof-hashes.py',
        'docs/theorem-inventory.json')]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(paths)}


def checked_command(args, cwd):
    result = subprocess.run(args, cwd=str(cwd), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            universal_newlines=True)
    if result.returncode:
        raise SystemExit('Dependency integrity command failed: {}\n{}'.format(' '.join(args), result.stderr.strip()))
    return result.stdout.strip()


def dependency_snapshot():
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))
    records = {}
    for package in manifest['packages']:
        if package['type'] != 'git':
            raise SystemExit('Unverified non-git dependency: ' + package['name'])
        path = ROOT / manifest['packagesDir'] / package['name']
        if not path.is_dir():
            raise SystemExit('Missing dependency checkout: ' + str(path))
        top = checked_command(['git', 'rev-parse', '--show-toplevel'], path)
        if Path(top).resolve() != path.resolve():
            raise SystemExit('Dependency is not its own git checkout: ' + str(path))
        head = checked_command(['git', 'rev-parse', 'HEAD'], path)
        if head != package['rev']:
            raise SystemExit('Dependency revision mismatch: {} expected={} actual={}'.format(
                package['name'], package['rev'], head))
        dirty = checked_command(['git', 'status', '--porcelain', '--untracked-files=all'], path)
        if dirty:
            raise SystemExit('Dirty dependency checkout {}:\n{}'.format(package['name'], dirty))
        records[package['name']] = {'revision': head, 'expected_revision': package['rev'],
                                    'tracked_and_untracked_clean': True}
    pin = (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    expected = re.fullmatch(r'leanprover/lean4:v(\d+\.\d+\.\d+)', pin)
    version = checked_command(['lake', 'env', 'lean', '--version'], ROOT)
    actual = re.search(r'Lean \(version (\d+\.\d+\.\d+)(?:,|\))', version)
    if not expected or not actual or expected[1] != actual[1]:
        raise SystemExit('Actual Lean version does not match toolchain pin: {} / {}'.format(pin, version))
    return {'lean_toolchain': pin, 'actual_lean_version': version, 'packages': records}


def write_checked(current, verify, write, description):
    if verify:
        before = json.loads(verify.read_text(encoding='utf-8'))
        changed = [p for p in sorted(set(before) | set(current)) if before.get(p) != current.get(p)]
        if changed:
            raise SystemExit(description + ' changed during verification: ' + ', '.join(changed))
    write.parent.mkdir(parents=True, exist_ok=True)
    write.write_text(json.dumps(current, indent=2) + '\n', encoding='utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, required=True)
    parser.add_argument('--verify', type=Path)
    parser.add_argument('--dependency-write', type=Path)
    parser.add_argument('--dependency-verify', type=Path)
    args = parser.parse_args()
    if args.dependency_verify and not args.dependency_write:
        parser.error('--dependency-verify requires --dependency-write')
    current = snapshot()
    # Validate every requested input before overwriting either evidence file.
    dependencies = dependency_snapshot() if args.dependency_write else None
    if args.verify:
        before = json.loads(args.verify.read_text(encoding='utf-8'))
        changed = [p for p in sorted(set(before) | set(current)) if before.get(p) != current.get(p)]
        if changed:
            raise SystemExit('Proof inputs changed during verification: ' + ', '.join(changed))
    if dependencies is not None:
        write_checked(dependencies, args.dependency_verify, args.dependency_write, 'Dependency inputs')
    write_checked(current, args.verify, args.write, 'Proof inputs')
    print('Proof input hashes: {} unchanged files'.format(len(current)) if args.verify
          else 'Proof input snapshot: {} files'.format(len(current)))
    if dependencies is not None:
        print('Dependency integrity: {} pinned clean checkouts; {}'.format(
            len(dependencies['packages']), dependencies['actual_lean_version']))


if __name__ == '__main__':
    main()
