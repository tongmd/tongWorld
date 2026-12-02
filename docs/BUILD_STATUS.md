# Build status

The December 2, 2026 local verification used Lean and mathlib **v4.19.0**.
The source inventory contains **1061 public theorems in 159 modules**, including
30 new public theorems in three hierarchical-selection modules. The kernel
audit also traversed private and generated declarations.

| Check | Result |
|---|---|
| Complete make check | Exit 0. Every existing module, all three hierarchical-selection modules, and the combined root import built |
| Public and kernel axiom audits | 2398 theorem declarations within 3031 safe project declarations. Observed axioms are limited to propositional extensionality, classical choice, and quotient soundness |
| Source and dependency integrity | 169 proof-input SHA-256 values matched before and after the run. All nine dependency checkouts matched the pins and were clean |
| Source policy | Zero proof placeholders, authored axioms, unsafe declarations, or disabled kernel checks |
| Focused paper | 20 pages with no blank pages |
| Monograph | 93 pages. New mathematical results in Section 5 and completed experiments in Section 12 |
| LaTeX checks | Both PDFs compiled with zero errors, undefined references or citations, warnings, or overfull boxes |
| Numerical reproducibility | Two runs of the new driver produced byte-identical JSON and a byte-identical vector PDF. Independent enumeration reproduced the full FVS, packing, and SCC-depth histogram and checked the local failure probabilities for five representative tournaments |
| Visual checks | Both paper overviews, the updated pages, and the rasterized hierarchical figure were inspected |

The [54-item claim ledger](../paper/PROOF_SKELETON.md) identifies the assumptions
and scope of each result. The [formalization guide](FORMALIZATION.md) links the
operational proofs to the source modules. The optimized interior KL expression
and the exact cycle-counting recurrence are manuscript derivations. The kernel
checks the explicit uniform Chernoff exponent and the independent
task-to-binomial likelihood.

## Reproduce the evidence

Run *make check* from the repository root. The Lean check writes the complete
public axiom output to **build/axioms.log**, the kernel report to
**build/kernel-audit.log**, and both proof-input and dependency snapshots to
**build/proof-source-hashes.json** and **build/dependency-integrity.json**. The
[GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)
runs the corresponding checks and uploads both PDFs and Lean reports for the
revision it builds.

Run the [Python driver](../scripts/run_order_selection_experiments.py) to
reproduce the [JSON results](../experiments/order_selection_results.json) and
[vector figure](../paper/figures/order_selection_experiments.pdf). The numerical
census is exact for tournaments with three through five vertices. The sparse
posteriors use sampled graph priors and exact per-graph task likelihoods.

Run the [hierarchical driver](../scripts/run_hierarchical_selection_experiments.py)
for the [six-vertex census](../experiments/hierarchical_selection_results.json)
and [phase diagram](../paper/figures/hierarchical_phase_diagram.pdf).

The [historical build summary](verification/verification-summary.json) records
the earlier tournament and continuous-physics verification separately.
