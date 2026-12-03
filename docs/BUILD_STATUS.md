# Build status

The December 3, 2026 local verification used Lean and mathlib **v4.19.0**.
The inventory records **1,172 public theorems in 163 modules** for
[*The Emergence of Order and Complexity from Computational Constraints*](../paper/OrderSelection.pdf)
and the TongWorld monograph. ComputationalCrystallization adds 38 public
theorems. The 162 pre-existing Lean module sources match commit `121b5ac`
byte for byte.

| Check | Result |
|---|---|
| Complete `make check` | Exit 0. All modules and the root import built, both axiom audits passed, and both PDFs compiled |
| Public axiom audit | 1,172 entries. The only observed axioms are `propext`, `Classical.choice` and `Quot.sound` |
| Kernel audit | 2,894 theorem declarations within 3,626 safe project declarations. Zero custom axioms |
| Source and dependency integrity | 173 proof-input SHA-256 values matched before and after the run. Nine dependency checkouts were clean and matched their pins |
| Source policy | Zero proof placeholders, authored axioms, unsafe declarations or disabled kernel checks |
| Standalone paper | 19 pages with six main sections, Methods and four embedded vector figures |
| Monograph | 98 pages. The updated standalone title appears on page 31 and the new formalization entry appears on page 96 |
| LaTeX and visual checks | Zero final LaTeX errors, warnings, undefined references or citations, overfull or underfull boxes, or blank pages. All four figures and both papers were inspected |
| Working files | Zero LaTeX intermediates and zero `.aris/` files under `paper/`. Build logs and intermediates are under `build/` |
| Numerical reproducibility | Two runs produced byte-identical JSON and four vector PDFs using Python 3.14.7, NumPy 2.4.4 and Matplotlib 3.10.9 |

The [76-item claim ledger](../paper/PROOF_SKELETON.md) links manuscript claims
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
data and verifies the sparse filtration by explicit edge and SCC equality.
The earlier experiment drivers are retained for reproduction.
[Crystallization driver](../scripts/run_crystallization_experiments.py) ·
[Modular hierarchy driver](../scripts/run_modular_hierarchy_experiments.py) ·
[Hierarchical driver](../scripts/run_hierarchical_selection_experiments.py) ·
[Order selection driver](../scripts/run_order_selection_experiments.py)

| Artifact | SHA-256 |
|---|---|
| [Crystallization dataset](../experiments/crystallization_results.json) | `47cf2da636b9f596ecb86a53080e6f6925db30812d313bf3df2bd1bb4161f552` |
| [Figure 1 · Mechanism and phases](../paper/figures/fig1_crystallization_mechanism.pdf) | `8e15587c28689377a857f4713dface8a83e94890ecc550724cf4ea695e309c7a` |
| [Figure 2 · Equation of state and scaling](../paper/figures/fig2_statmech_eos_scaling.pdf) | `6589df6ab3c888502d2590f2aa278b2bafbe06135d5b1249e31f45d026b05a9f` |
| [Figure 3 · Cross-model comparisons](../paper/figures/fig3_cross_model_universality.pdf) | `261c0701aaeb7560918e675ed494323eb18114d209e029f4aac379f89a466750` |
| [Figure 4 · Multiscale filtration](../paper/figures/fig4_multiscale_dendrogram.pdf) | `01c596332786fc78a3f5fd4cc2523b33f9513914c925be52fc01c5f2d1a34051` |
