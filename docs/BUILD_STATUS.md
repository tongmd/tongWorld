# Build status

Verified on December 2, 2026 with pinned Lean/mathlib **v4.19.0**. The complete run checks **1002 public theorems in 152 modules**. The kernel scan covers **2268 theorem declarations** within **2835 safe project declarations**.

| Check | Result |
|---|---|
| Complete `scripts/check-lean.sh` | PASS, every module, root import, public audit and independent kernel scan |
| Proof-input consistency | PASS, 162 before/after SHA-256 values agree |
| Transitive axioms | Only `propext`, `Classical.choice`, `Quot.sound` |
| Source policy | No proof placeholders, authored axioms, unsafe declarations or disabled kernel checking |
| Dependency integrity | Nine actual checkouts match their pinned revisions and are clean |
| Manuscript | 86 pages, latexmk PASS, no unresolved references or overfull boxes |
| Layout | Full document overview and changed pages inspected; all PDF fonts embedded |
| Independent review | Complete new mechanism and controls reviewed against actual sources, with exact small-world enumeration |

The complete local run builds the combined library through its actual root imports. The new modules prove intervention feasibility, actual product probability laws, exact world counts, the derived failure gap, posterior concentration, common rank, positive-price robustness, and the shared-budget counterexample. The old continuous-physics modules remain in the same full audit.

## Retained evidence

- [Verification summary](verification/verification-summary.json).
- [Exact proof inputs](verification/proof-source-hashes.json).
- [Actual dependency revisions](verification/dependency-integrity.json).
- [Complete build](verification/full-build-temporal-20261202.log).
- [Public axiom audit](verification/axioms-temporal-20261202.txt).
- [Kernel audit](verification/kernel-audit-temporal-20261202.txt).
- [Paper build](verification/paper-build-temporal-20261202.log).
- [Fresh independent review](../paper/.aris/traces/proof-checker/20261202/temporal-final-review/PROOF_AUDIT.md).
- [Previous complete verification](verification/continuous-20261202/verification-summary.json).

The [public workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) independently repeats the Lean and paper checks for each pushed revision. Its status must be read for the actual commit. Ordinary Lean linter warnings remain. LaTeX reports one underfull bibliography line, with no clipping or unresolved content.

## Scope

The [44-item ledger](../paper/PROOF_SKELETON.md) distinguishes formal conclusions from external background theorems and physical hypotheses. The new finite theorem selects a common logical dependency order in the stated operational ensemble. It does not establish metric time, Lorentzian continuum emergence, or a physical derivation of the entire universe. Declaration counts include proof helpers and are not counts of scientific contributions.
