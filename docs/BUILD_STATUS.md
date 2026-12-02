# Build status

The December 3, 2026 local run used Lean and mathlib **v4.19.0**.
The source inventory contains **1115 public theorems in 161 modules**.
TournamentRigidity adds 26 public theorems and ModularHierarchySelection
adds 28. All 159 prior source modules remain intact.

| Check | Result |
|---|---|
| Complete `make check` | Exit 0. The 161 modules and root import built, both axiom audits passed, and both papers compiled |
| Public axiom audit | All 1115 inventory entries printed. The observed axioms are `propext`, `Classical.choice`, and `Quot.sound` |
| Kernel audit | 2658 theorem declarations within 3341 safe project declarations, including private and generated proofs. Zero custom axioms |
| Source and dependency integrity | 171 proof-input SHA-256 values matched before and after the run. The nine dependency checkouts were clean and matched their pins |
| Source policy | Zero proof placeholders, authored axioms, unsafe declarations, or disabled kernel checks |
| Focused paper | 25 pages. The new results and experiments appear in Section 7, with the formalization references in Table 4 |
| Monograph | 98 pages. The new results appear in Section 5 and the experiments in Section 12 |
| LaTeX and visual checks | Zero errors, warnings, undefined references or citations, overfull boxes, or blank pages. The vector figure and updated pages were inspected |
| Working files | LaTeX intermediates are in `build/latex-intermediates/`. There are no LaTeX intermediates or `.aris/` files under `paper/` |
| Numerical reproducibility | Two runs produced byte-identical JSON and vector PDF. The new census matches every existing six-vertex bin |

A separate enumeration of parent maps and bias signs reproduced the failure
laws for the canonical modular tournaments and the giant SCCs on four, five,
and six vertices. The graded experiment certified at least 99.9% target
posterior mass by 100,000 episodes with integer arithmetic.

| Reproduced artifact | SHA-256 |
|---|---|
| [Modular census and posterior data](../experiments/modular_hierarchy_results.json) | `8425a8459ecc6ab1553b775b78f4c37b8fc7ba781c8946ad9ba3c3b2df49373e` |
| [Four-panel vector figure](../paper/figures/modular_hierarchy_phase_transition.pdf) | `9ac63ed5ed38f195abdf86d1ba492475cd6b78583e3de97cc78fdd43a5c58b8b` |

The [62-item claim ledger](../paper/PROOF_SKELETON.md) identifies the assumptions
and scope of each result. The [formalization guide](FORMALIZATION.md) links those
claims to the checked declarations. The labelled modular-tournament count and the
leading growth orders for the schedules are manuscript derivations. The kernel
checks the exact power-law cutoff, the two divergence limits, and the logarithmic
nesting depth on powers of three.

## Reproduce the evidence

Run `make check` from the repository root. Its Lean step writes the public
axiom output to `build/axioms.log` and the kernel report to
`build/kernel-audit.log`. The proof-input and dependency snapshots are in
`build/proof-source-hashes.json` and `build/dependency-integrity.json`.
The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)
runs the checks and uploads both PDFs and the Lean reports for its revision.

Run the [modular hierarchy driver](../scripts/run_modular_hierarchy_experiments.py)
with Python, NumPy, and Matplotlib to re-create the new census and figure.
It checks the [original six-vertex data](../experiments/hierarchical_selection_results.json)
produced by the [hierarchical driver](../scripts/run_hierarchical_selection_experiments.py).
The [order-selection driver](../scripts/run_order_selection_experiments.py)
reproduces the [earlier numerical results](../experiments/order_selection_results.json)
and [vector figure](../paper/figures/order_selection_experiments.pdf).

The [historical build summary](verification/verification-summary.json) records
the earlier tournament and continuous-physics verification separately.
