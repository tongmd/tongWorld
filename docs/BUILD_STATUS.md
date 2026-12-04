# Build status

The workspace pins Lean and mathlib **v4.19.0**. The audit covers **181 Lean 4
modules**, **1,464 public theorems**, **4,007 kernel theorem declarations**,
and **5,078 safe declarations**. The only approved axioms are `propext`,
`Classical.choice` and `Quot.sound`. The baseline has zero `sorry` and zero
custom axioms.

| Check | Result |
| --- | --- |
| Lean | All 1,464 public entries passed. The kernel audit covered 4,007 theorem declarations and 5,078 safe declarations. |
| Input and dependency integrity | 191 proof inputs had identical SHA-256 hashes before and after auditing. The nine dependency checkouts matched their pins. |
| Canonical PDFs | [Paper I](../paper/OrderSelection.pdf) (27 pages), [Paper II](../paper/ConfigurationStatisticalMechanics.pdf) (32 pages), [Monograph](../paper/TongWorld.pdf) (127 pages). |
| PDF checks | All three active manuscripts have zero LaTeX errors, unresolved citations or references, overfull hboxes and blank pages. The source scan found no missing backslashes in the checked command patterns. |
| LaTeX intermediates | `build/latex-intermediates/` contains the compiler outputs other than the three PDFs copied into `paper/`. |
| Release preservation | The four pre-consolidation source/PDF pairs were checked byte for byte against the original release tree. [Archive](../paper/archive/) |
| Experiment repetition | Double runs in scratch directories matched each of the 11 generated JSON and PDF files across runs and against the committed artifacts. |

## Reproduce the checks

Run `make check` from the repository root. The public and kernel axiom
reports are written to `build/axioms.log` and `build/kernel-audit.log`.
Source and dependency snapshots are in `build/proof-source-hashes.json`
and `build/dependency-integrity.json`. The continuous integration workflow
repeats the builds and numerical hash checks. Run `python3 scripts/run_multiscale_variational_experiments.py` with NumPy, SciPy and Matplotlib for the continuous and multiscale datasets. [Verification workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

For the [law-selection results](../experiments/law_selection_results.json),
run the [law-selection driver](../scripts/run_law_selection_experiments.py)
with NumPy, SciPy, and Matplotlib in a scratch checkout. It regenerates the
JSON and the five vector figures at their fixed relative paths. The data
distinguish the direct Haar ESS check from the exact moment polynomial,
numerical quadrature and importance sampling. In the finite graph results
the reported with-replacement gaps use a different sampler from the quenched
graphs. The matched Jensen estimates have separate fields.

The Phase V driver generates the heterogeneous law and topological PDFs and tests the critical posterior, finite code and record-dilation examples. [Driver](../scripts/run_heterogeneous_and_topological_experiments.py) · [Results](../experiments/heterogeneous_and_topological_results.json)

The Figure 6 driver uses NumPy, SciPy, NetworkX and Matplotlib. Its JSON records finite sparse graph estimates, tree correlations, Witten spectra and observer-transfer residuals. [Driver](../scripts/run_complete_derivation_experiments.py) · [Results](../experiments/complete_derivation_results.json) · [Figure 6](../paper/figures/ls_fig6_quenched_witten_os.pdf)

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

## Canonical manuscripts and audits

[Paper I](../paper/OrderSelection.pdf) ·
[Paper II](../paper/ConfigurationStatisticalMechanics.pdf) ·
[Monograph](../paper/TongWorld.pdf) ·
[Release archive](../paper/archive/) ·
[Insight ledger](INSIGHT_LEDGER.md) ·
[Migration map](MANUSCRIPT_MIGRATION.md) ·
[Topological selection audit](TOPOLOGICAL_SELECTION_AUDIT.md)
