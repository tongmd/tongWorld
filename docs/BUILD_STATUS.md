# Build status

Verified on December 2, 2026 with the pinned Lean/mathlib **v4.19.0** toolchain and dependency lockfile. The full run checks **824 public declarations in 137 modules**. The independent kernel scan additionally covers **2013 theorem declarations**, including private helpers and generated theorems, within **2492 safe project declarations**.

| Check | Result |
|---|---|
| Complete `scripts/check-lean.sh` | PASS: source inventory, every module, root import, public audit and kernel audit |
| Proof-input consistency | PASS: 147 before/after SHA-256 values agree |
| Transitive axioms | Only `propext`, `Classical.choice`, `Quot.sound`; no proof placeholders or unapproved axioms |
| Dependency integrity | PASS: all nine actual checkouts match their pinned revisions and are clean; actual Lean version matches the toolchain |
| Public audit coverage | Exact equality with the 824-declaration source inventory |
| Manuscript | 77 A4 pages; `latexmk` PASS; no overfull boxes or unresolved references |
| Layout | Rendered information, Jacobi, field, Einstein, entropy and coverage pages inspected |
| Public reproduction | [Lean and LaTeX workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats the checks on pushed revisions |

The local run reuses compiled dependencies whose Lean traces match the exact sources. Previously completed secondary builds were copied only after source, toolchain, lockfile and compiled-artifact hashes agreed. The full normal Lake build and both audits then ran on the combined library. The public Linux workflow is configured to independently compile the committed sources. Its run status is reported by GitHub for each revision.

## Retained evidence

- [Machine-readable verification summary](verification/verification-summary.json).
- [Exact proof inputs](verification/proof-source-hashes.json).
- [Actual dependency revisions and toolchain](verification/dependency-integrity.json).
- [Complete build output](verification/full-build-20261202.log).
- [Every public theorem's axiom dependencies](verification/axioms-continuous-20261202.txt).
- [Independent kernel-environment audit](verification/kernel-audit-20261202.txt).
- [Paper build output](verification/paper-build-20261202.log).
- [Hash-specific source reviews](../paper/.aris/traces/proof-checker/20261202/).

The earlier 43- and 170-declaration reports remain historical evidence for their own source revisions. The current reports and hashes certify this expansion. The build emits ordinary Lean linter warnings for some unused variables and redundant tactics; no compilation or proof-check error remains.

## Interpretation

A kernel check establishes the actual theorem under its stated hypotheses. [Formalization coverage](FORMALIZATION.md) and the [40-item ledger](../paper/PROOF_SKELETON.md) distinguish checked mathematical chains, named external background results and open physical hypotheses. The theorem counts include intermediate lemmas and are not counts of scientific contributions.
