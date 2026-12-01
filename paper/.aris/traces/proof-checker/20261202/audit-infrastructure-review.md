# Audit infrastructure review

Initial independent review found and repaired coverage defects under explicit root authorization. Final regression verification: PASS. Root independently inspected the then-current scripts and reports a successful full kernel preflight (2013 theorem declarations, 2492 safe declarations).

- `scripts/theorem-inventory.py`: `d1f75810d6cc2dc8458838cb7ae05b4a613d105e5f33cea99f9b5d0644ccd56a`
- `scripts/KernelAudit.lean`: `2f01da245d11f18d6676587e1fc4b1500e9edba60661e3c8c80d9e801a83fb9c`
- `scripts/proof-hashes.py`: `3e511b29633f9dd0592799d154170ca74cb3b81f6fb9cb608d6c8766f1dfab8b`
- `scripts/check-lean.sh`: `0a6f2dbd39da9ae41c7bca7fdc785dac798b448d814fb65a600a8db9afd54da4`

The theorem inventory could omit a name on the line after theorem/lemma and misinterpret comment delimiters inside strings. Offset-preserving nested-comment/string/raw-string/character lexical masking, multiline public-header recognition, explicit unsupported quoted-header rejection. Existing798 entries retain their exact names and source lines; newly integrated Eikonal/Continuum modules add26.

Flat module discovery omitted future nested modules from inventory, build and input hashes. One recursive module discovery function shared by inventory, build list and source hashes; hidden components and AppleDouble files excluded; proper dotted module names; missing nested root imports rejected.

An unused safe def/opaque proof containing parenthesized sorry bypassed both the text grep and theorem-only kernel scan. Lexical source policy recognizes punctuation-delimited sorry/admit and authored unsafe/axiom declarations in all modules plus the root. Kernel collection covers every safe project declaration, including unused proof-valued defs and opaque values.

Unconditional project axiom rejection falsely classified Lean unsafe compiler specialization artifacts as mathematical axioms. Reject every safe project axiom, skip unsafe artifacts as starting declarations, retain strict three-foundation allowlist for all transitive dependencies of safe declarations.

Lockfile hashing alone did not validate actual installed dependency trees or actual compiler version. Before/after dependency artifact checks each Git checkout root, exact locked HEAD, tracked/untracked cleanliness and actual Lean version against lean-toolchain.

Validation: 17 source/inventory/hash/dependency checks and 5 actual pinned Lean kernel fixtures passed. Negative proof fixtures live outside the proof library. Their compiler and audit results are retained in `audit-infrastructure-regressions/`. All nine actual dependency HEADs equal the lockfile and their tracked/untracked trees are clean.

CollectAxioms visits kernel-checked declaration types and values, recursively following definitions, opaque values, constructors and inductives. Reusing its visited/axiom union across safe declarations preserves the allowlist test.

Origin module lookup, rather than declaration namespace spelling, covers root-escaped, private and generated declarations from TongWorld and all TongWorld.* modules.

Unsafe compiler artifacts are not an allowlist exemption for transitive safe dependencies. If reached by collection, any nonstandard axiom still fails.

set -euo pipefail propagates compiler and piped audit failures. The module list is materialized by a separately checked command, avoiding process-substitution error masking.

Source hashes include recursive project modules, root imports, public audit, inventory metadata, all four audit scripts, toolchain pin and dependency lock/config. Package integrity is separately recorded without hashing thousands of dependency files.

This is a source/dependency freeze guard under the normal trusted Lean toolchain and compiled-cache model, not a hermetic or adversarial filesystem sandbox.

Before/after hashes detect persistent changes; transient changes reverted before the final snapshot are outside that guarantee. Source freeze coordination remains part of this session workflow.

Version verification and Git integrity do not independently authenticate arbitrary malicious compiler executables or forged olean caches. Existing official pinned dependencies and prior checked artifact provenance are the trusted build inputs.

The source inventory intentionally covers the documented declaration style and fails closed on detected unsupported headers; the independent kernel scan, not its regex count, is the proof-dependency coverage mechanism.
