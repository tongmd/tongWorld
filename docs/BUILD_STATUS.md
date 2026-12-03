# Build status

The workspace pins Lean and mathlib **v4.19.0**. The inventory records
**1,294 public theorems across 168 modules**, including 31 in
[ConfigurationSpaceCrystallization](../TongWorld/ConfigurationSpaceCrystallization.lean)
and 23 in [MultiscaleVariationalRG](../TongWorld/MultiscaleVariationalRG.lean).
All 168 module sources match the Round A baseline at `69b5a97`. The audited
library supports the [order-selection paper](../paper/OrderSelection.pdf),
the [multiscale variational paper](../paper/MultiscaleVariational.pdf), and
the [monograph](../paper/TongWorld.pdf).

| Check | Result |
|---|---|
| Complete `make check` | Exit 0 using the pinned toolchain. All three manuscripts compile and both Lean axiom audits pass |
| Public axiom audit | 1,294 entries. The only observed axioms are `propext`, `Classical.choice` and `Quot.sound` |
| Kernel audit | 3,435 theorem declarations within 4,318 safe project declarations. Zero custom axioms |
| Source and dependency integrity | All 178 proof-input SHA-256 values agree before and after the audit. Nine dependency checkouts match their pins and are clean |
| Source policy | Zero proof placeholders, authored axioms, unsafe declarations or disabled kernel checks |
| Order-selection paper | 24 pages. The released source and PDF are byte-identical to the baseline |
| Multiscale variational paper | 23 pages, including four vector figures and the theorem inventory for both companion modules |
| Monograph | 99 pages, with a new multiscale subsection, reference, and formalization entries |
| LaTeX and visual checks | Zero final errors, warnings, undefined references and citations, overfull boxes, or blank pages |
| Working files | No LaTeX intermediates or `paper/.aris/` files. Build logs and output intermediates are under `build/` |
| Numerical reproducibility | Two fresh multiscale runs produce byte-identical JSON and four vector PDFs under Python 3.14.7, NumPy 2.4.4, SciPy 1.18.0, and Matplotlib 3.10.9 |

The [96-item claim ledger](../paper/PROOF_SKELETON.md) links the manuscript
claims to the proofs and data. The [formalization guide](FORMALIZATION.md) and
[declaration inventory](theorem-inventory.json) describe the checked library.
The typical-tournament curves use measured conditional failure rates to
evaluate a representative-score proxy. The uniform deficit certificate is
a separate analytic bound. The exact Gibbs and shift-network panels use the
specified finite task and edge laws.

## Reproduce the checks

Run `make check` from the repository root. The public and kernel axiom
reports are written to `build/axioms.log` and `build/kernel-audit.log`.
Source and dependency snapshots are in `build/proof-source-hashes.json`
and `build/dependency-integrity.json`. The continuous integration workflow
repeats the builds and numerical hash checks. Run `python3 scripts/run_multiscale_variational_experiments.py` with NumPy, SciPy and Matplotlib for the continuous and multiscale datasets. [Verification workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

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

## Multiscale result hashes

| Artifact | SHA-256 |
|---|---|
| [multiscale_variational_results.json](../experiments/multiscale_variational_results.json) | `3f7a6a6497e1b4e4fc494cc4d1e2d404109f9c45190870f11bff70f2ccbaed12` |
| [mv_fig1_config_crystallization.pdf](../paper/figures/mv_fig1_config_crystallization.pdf) | `1e8ec6fb849bcd4728cb440ec4f2cbd482e63b67483d3cdc8987f416c5897229` |
| [mv_fig2_emergent_rg.pdf](../paper/figures/mv_fig2_emergent_rg.pdf) | `492b4d7cc19ef84f127424dd9ebf02cd2e3f4b3b80f8982dfc87f2eb1b151dfd` |
| [mv_fig3_greedy_vs_global.pdf](../paper/figures/mv_fig3_greedy_vs_global.pdf) | `fb0f1df708e5df069013f06f3684494ef03b063039f1891bae908d08856f3647` |
| [mv_fig4_universality_robustness.pdf](../paper/figures/mv_fig4_universality_robustness.pdf) | `f7d5c083f195b1cf79570193ac1a097f7c52133e044a8a0b58b21c619d9c656d` |
