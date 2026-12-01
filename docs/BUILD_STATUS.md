# Build status

Expanded version verified on December 1, 2026 with Lean/mathlib **v4.19.0**, the committed dependency lockfile, and the [exact proof-source hashes](verification/proof-source-hashes.json).

| Check | Result |
|---|---|
| Complete `lake build` | PASS on a CPU Linux verification host |
| `scripts/check-lean.sh` | PASS: inventory, root imports, placeholder scan, full build and axiom audit |
| Public theorem coverage | 170 unique declarations in 14 modules; exact source/audit equality verified |
| Transitive axiom dependencies | Only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` |
| Local versus compiled sources | SHA-256 equality for all 14 modules, root imports and Audit.lean |
| Manuscript | 46 A4 pages; local `latexmk` PASS; no overfull boxes or unresolved references |
| Layout inspection | Rendered main-text additions, proof appendices and coverage table inspected |
| Automated public verification | [Lean and LaTeX workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml), run for each pushed commit |

The [170-declaration axiom report](verification/axioms-expanded-20261201.txt) is copied byte for byte from the successful full build. SHA-256: `af15a87c5bc26f595c944e2514e11f57ec0750c9ab39cbdff5967d73de872810`.

The [earlier 43-declaration report](verification/axioms-5cf5ce5.txt) remains available as historical evidence; it does not certify the expanded source. The expansion closes arbitrary-sublinear concentration, full finite Gibbs minimization, finite-DAG construction, exact lattice counting, actual probability/complex-matrix models, and several former scalar-only gaps. See [coverage](FORMALIZATION.md).

## Resolved build issues

The earlier public workflow failures concerned the missing lockfile and two simplification mismatches; both were repaired before this expansion. During the expansion, the integration check found a missing remote inventory directory, Python 3.6 incompatibility in the inventory guard, and macOS archive metadata sidecars. The guard now uses explicit UTF-8 and Python 3.6-compatible syntax, and recognizes sidecars as metadata. The first full LaTeX integration exposed a form-feed escape in a Fisher equation; it was replaced with the intended `\frac`. Failed attempts were preserved during development; all final checks were rerun against the corrected sources.

## Interpretation

A successful kernel check proves exactly the declaration under its explicit hypotheses. The proof ledger separately records manuscript-only analytic derivations, imported mathematical results and open physical bridges.
