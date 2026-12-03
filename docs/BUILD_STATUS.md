# Build status

The December 3, 2026 local verification used Lean and mathlib **v4.19.0**.
The inventory records **1,189 public theorems in 164 modules** for
[*The Emergence of Order and Complexity from Computational Constraints*](../paper/OrderSelection.pdf)
and the TongWorld monograph. ExactCriticalWindow adds 17 public theorems.
The 163 pre-existing Lean module sources match commit `00b1d0d` byte for byte.
The full-ensemble renewal, large-SCC negligibility and sharp threshold are
manuscript results; see the [Lean coverage notes](FORMALIZATION.md) for the
critical-window ingredients checked by the kernel.

| Check | Result |
|---|---|
| Complete `make check` | Exit 0. All modules and the root import built, both axiom audits passed, and both PDFs compiled |
| Public axiom audit | 1,189 entries. The only observed axioms are `propext`, `Classical.choice` and `Quot.sound` |
| Kernel audit | 2,964 theorem declarations within 3,708 safe project declarations. Zero custom axioms |
| Source and dependency integrity | 174 proof-input SHA-256 values matched before and after the run. Nine dependency checkouts were clean and matched their pins |
| Source policy | Zero proof placeholders, authored axioms, unsafe declarations or disabled kernel checks |
| Standalone paper | 21 pages with six main sections, Methods and four embedded vector figures |
| Monograph | 98 pages. The critical-window reference is on page 31 and the formalization update is on page 96 |
| LaTeX and visual checks | Zero final LaTeX errors, warnings, undefined references or citations, overfull or underfull boxes, or blank pages. Figure 2, the standalone layout and the revised monograph pages were inspected |
| Working files | Zero LaTeX intermediates and zero `.aris/` files under `paper/`. Build logs and intermediates are under `build/` |
| Numerical reproducibility | Two runs produced byte-identical JSON and four vector PDFs using Python 3.14.7, NumPy 2.4.4 and Matplotlib 3.10.9 |

The [77-item claim ledger](../paper/PROOF_SKELETON.md) links manuscript claims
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
The earlier experiment drivers are retained for reproduction.
[Crystallization driver](../scripts/run_crystallization_experiments.py) ·
[Modular hierarchy driver](../scripts/run_modular_hierarchy_experiments.py) ·
[Hierarchical driver](../scripts/run_hierarchical_selection_experiments.py) ·
[Order selection driver](../scripts/run_order_selection_experiments.py)

| Artifact | SHA-256 |
|---|---|
| [Crystallization dataset](../experiments/crystallization_results.json) | `3c766768e2e3ebf1991bed659d699782f351c6756d7e3062e66bfb4282641fac` |
| [Figure 1 · Mechanism and phases](../paper/figures/fig1_crystallization_mechanism.pdf) | `8e15587c28689377a857f4713dface8a83e94890ecc550724cf4ea695e309c7a` |
| [Figure 2 · Equation of state and scaling](../paper/figures/fig2_statmech_eos_scaling.pdf) | `1592d503cc5538bb3dcce9c44bc8127ab5b440ad9e9fa499935f9fff5717514b` |
| [Figure 3 · Cross-model comparisons](../paper/figures/fig3_cross_model_universality.pdf) | `261c0701aaeb7560918e675ed494323eb18114d209e029f4aac379f89a466750` |
| [Figure 4 · Multiscale filtration](../paper/figures/fig4_multiscale_dendrogram.pdf) | `01c596332786fc78a3f5fd4cc2523b33f9513914c925be52fc01c5f2d1a34051` |
