# Build status

Verified on December 1, 2026 in [GitHub Actions run 46639137938](https://github.com/tongmd/tongWorld/actions/runs/46639137938), commit `5cf5ce559607505821ad5836e73b440721d5f36b`.

| Check | Result |
|---|---|
| Lean 4.19.0 `lake build` | PASS on the GitHub Linux runner |
| `scripts/check-lean.sh` | PASS, including the placeholder scan and axiom audit |
| Public theorem coverage | 43 unique declarations, all included in `Audit.lean` and the downloaded audit |
| Transitive axiom dependencies | Only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` |
| Dependency versions | Lean and mathlib v4.19.0, with all transitive revisions pinned in `lake-manifest.json` |
| LaTeX | PASS in CI and locally; 23 A4 pages |
| Teaser and layout | New teaser on page 2 rendered and inspected; seven figures retained, with no overfull boxes or unresolved references in the final local log |
| Public repository | [tongmd/tongWorld](https://github.com/tongmd/tongWorld) |

The [downloaded axiom report](verification/axioms-5cf5ce5.txt) is preserved byte for byte from the successful run. SHA-256: `19b90ef8a72daab892d3370dc7ba8e13521ab929d0fb71508ea346ef612ac4ae`. The proof library and audit sources are unchanged by this documentation update.

## Resolved failures

The [initial run](https://github.com/tongmd/tongWorld/actions/runs/46636786321) stopped before Lean compilation because `lake-manifest.json` was missing. The lockfile now pins the exact mathlib v4.19.0 dependency revisions.

The [next run](https://github.com/tongmd/tongWorld/actions/runs/46638527845) reached the compiler and found two simplification mismatches in `two_type_concentration` and `finite_ratio_concentration`. Restricting simplification to `add_zero` and `div_one` preserves the pointwise quotient needed by `Tendsto.div`. The theorem statements and assumptions were unchanged. The subsequent run passed both jobs.

## Scope

Kernel checking establishes the mathematical declarations under their stated hypotheses. It does not establish the physical selection hypotheses, a continuum limit, full quantum reconstruction, or emergent gravitational dynamics. See [formalization coverage](FORMALIZATION.md).
