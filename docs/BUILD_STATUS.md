# Build status

The workspace pins Lean and mathlib **v4.19.0**.
The inventory records **1,240 public theorems in 166 modules** for
[*The Emergence of Order and Complexity from Computational Constraints*](../paper/OrderSelection.pdf)
and the TongWorld monograph. UnifiedCriticalWindow adds 22 public theorems.
All 165 pre-existing Lean module sources are byte-identical to the baseline.
The tournament-specific renewal identity, large-SCC negligibility and full
posterior conclusion remain manuscript results. See the [Lean coverage notes](FORMALIZATION.md) for the checked implications.

| Check | Result |
|---|---|
| Complete `make check` | Exit 0. All modules and the root import built, both axiom audits passed, and both PDFs compiled |
| Public axiom audit | 1,240 entries. The only observed axioms are `propext`, `Classical.choice` and `Quot.sound` |
| Kernel audit | 3,225 theorem declarations within 4,046 safe project declarations. Zero custom axioms. The only dependencies are the approved foundational axioms |
| Source and dependency integrity | 176 proof-input SHA-256 values matched before and after the run. Nine dependency checkouts were clean and matched their pins |
| Source policy | Zero proof placeholders, authored axioms, unsafe declarations or disabled kernel checks |
| Standalone paper | 24 pages with seven main sections, Methods and five embedded vector figures |
| Monograph | 99 pages. The new formalization row and two-sentence cross-reference are on page 96 |
| LaTeX and visual checks | Zero final LaTeX errors, warnings, undefined references or citations, overfull or underfull boxes, or blank pages. Figure 5 and the revised standalone and monograph pages were inspected |
| Working files | Zero LaTeX intermediates and zero `.aris/` files under `paper/`. Build logs and intermediates are under `build/` |
| Numerical reproducibility | Two runs produced byte-identical JSON and five vector PDFs using Python 3.14.7, NumPy 2.4.4 and Matplotlib 3.10.9 |

The [84-item claim ledger](../paper/PROOF_SKELETON.md) links manuscript claims
to proofs and data. The [formalization guide](FORMALIZATION.md) and [public
declaration inventory](theorem-inventory.json) describe the checked library.
The typical-tournament curves use measured conditional failure rates to
evaluate a representative-score proxy. The uniform deficit certificate is
a separate analytic bound. The exact Gibbs and shift-network panels use the
specified finite task and edge laws.

## Reproduce the checks

Run `make check` from the repository root. The public and kernel axiom
reports are written to `build/axioms.log` and `build/kernel-audit.log`.
Source and dependency snapshots are in `build/proof-source-hashes.json`
and `build/dependency-integrity.json`. The continuous integration workflow
repeats the builds and numerical hash checks. [Verification workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

Run `python3 scripts/run_crystallization_experiments.py` with NumPy and
Matplotlib to regenerate the census, simulation results and figures. The
driver checks the six-vertex census against the earlier hierarchical
data, cross-checks the critical-window classes against SCCs, and verifies the
sparse filtration by explicit edge and SCC equality. The six-vertex census
checks the Landau identity on all 32,768 orientations; the largest span to
triangle ratio is $2$ overall and $13/8$ within the strongly connected class.
The six-vertex permutation-group census uses exact cycle counts, including
disjoint triangle pairs, to reconstruct every score polynomial and reproduces the signed failure
histogram on all 32,768 orientations. The earlier
experiment drivers are retained for reproduction.
[Crystallization driver](../scripts/run_crystallization_experiments.py) ·
[Modular hierarchy driver](../scripts/run_modular_hierarchy_experiments.py) ·
[Hierarchical driver](../scripts/run_hierarchical_selection_experiments.py) ·
[Order selection driver](../scripts/run_order_selection_experiments.py)

| Artifact | SHA-256 |
|---|---|
| [Crystallization dataset](../experiments/crystallization_results.json) | `e1d0bfc92b631e084074b8b0ca2676659f81e7d8a2cdee73dd65c21826d24f33` |
| [Figure 1 · Mechanism and phases](../paper/figures/fig1_crystallization_mechanism.pdf) | `8e15587c28689377a857f4713dface8a83e94890ecc550724cf4ea695e309c7a` |
| [Figure 2 · Equation of state and scaling](../paper/figures/fig2_statmech_eos_scaling.pdf) | `1592d503cc5538bb3dcce9c44bc8127ab5b440ad9e9fa499935f9fff5717514b` |
| [Figure 3 · Cross-model comparisons](../paper/figures/fig3_cross_model_universality.pdf) | `261c0701aaeb7560918e675ed494323eb18114d209e029f4aac379f89a466750` |
| [Figure 4 · Multiscale filtration](../paper/figures/fig4_multiscale_dendrogram.pdf) | `01c596332786fc78a3f5fd4cc2523b33f9513914c925be52fc01c5f2d1a34051` |
| [Figure 5 · Observer measure and permutation groups](../paper/figures/fig5_observer_measure_universality.pdf) | `59b152eef4baffe35347a51433a15618cbc434a3b3f02392d02b84a6d630294f` |
