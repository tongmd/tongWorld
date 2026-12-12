# TongWorld

[![Verify TongWorld](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

[Interactive explorer](https://world.stonezhang.com/) · [Observer test](https://world.stonezhang.com/#tab-observer) · [Research notes](docs/RESEARCH_NOTES.md) · [Build record](docs/verification/current-build.json)

When does a pattern in one record help predict the next? TongWorld studies how finite observers, tasks and selection rules shape what we infer about a world. The four manuscripts cover categorical and continuous measurements, dependency order, statistical mechanics and geometric reconstruction.

## Try the observer test

Measure the same sample under four conditions. All four readings lie within the instrument tolerance of a single value. How likely is a second sample to pass the same test?

The [interactive study](https://world.stonezhang.com/#tab-observer) lets you change the readings and tolerance. Under independent uniform readings on $[0,1]$, a tolerance of $0.15$ allows a range of $0.30$. This occurs with probability $4(0.30)^3-3(0.30)^4=0.0837$.

Now let a fair coin choose between uniform sampling and uniform sampling restricted to passing records. A fresh coin for each sample leaves the next pass probability at 54.185%. With one coin shared by the two samples, a first pass raises it to about 92.9%. Both experiments give exactly the same distribution for the first record.

For categorical readings, vary the number of outcomes independently of the number of profiles the observer can store. With three possible readings per cell and two available profiles, 4,941 of the 531,441 possible three-by-four records pass. [Exact calculation](paper/derivations/observer-general.tex) · [Reproduce the counts](scripts/check_observer_small_arrays.py)

## Visual Highlights

### Crystallization on (S¹)ⁿ

![Circle phases, their resultant, and the free-energy minimum across the continuous transition](assets/animations/crystallization_phase_transition.gif)

The von Mises sample follows the equilibrium tilt while the free-energy minimum leaves zero at $\gamma=1$, where the critical radial exponent has quartic stiffness $3/4$. [Paper II](paper/ConfigurationStatisticalMechanics.pdf#page=12) · [Circle crystallization](TongWorld/ConfigurationSpaceCrystallization.lean) · [Critical fluctuations](TongWorld/CriticalFluctuations.lean)

### Collective Law Agreement

![Four-law interface network beside the equilibrium dominant-law fraction](assets/animations/heterogeneous_law_unification.gif)

Independent bubbles induce the dense Potts coupling, with a dominant-fraction jump from $1/4$ to $3/4$ at $\gamma_c=3\log 3/\log(1+0.9^2/2)\approx9.69$. [Paper II §9](paper/ConfigurationStatisticalMechanics.pdf#page=26) · [Law unification](TongWorld/HeterogeneousLawUnification.lean)

### Confinement and Phase

![Witten potential and ground state beside plaquette states with equal diagonal probabilities and opposite flip signs](assets/animations/witten_and_topological_phase.gif)

The von Mises density gives the Witten ground state $\sqrt{\rho_h}$, and the two loop witnesses have identical diagonal weights and opposite flip eigenvalues. [Monograph on localization](paper/TongWorld.pdf#page=46) · [Monograph on phase](paper/TongWorld.pdf#page=66) · [Witten conjugation](TongWorld/EndogenousGeometryAndOS.lean) · [Phase witness](TongWorld/QuantumPhaseIdentifiability.lean)

## Papers and formalization

- **Observer constraints.** [Physical Regularities from Observer Constraints](paper/ObserverConstraints.pdf) proves a finite bound and limiting posterior for general observations under bounded loss. It develops sharper bounds for binary responses. [LaTeX](paper/ObserverConstraints.tex) · [General measurement theorem](paper/derivations/observer-general.tex)
- **Paper I.** [Order, Memory and Complexity in Constrained Systems](paper/OrderSelection.pdf) develops finite operational order selection, autonomous memory, modular architecture, and the full tournament Poisson window. [Zenodo DOI](https://doi.org/10.5281/zenodo.25026111) · [LaTeX](paper/OrderSelection.tex)
- **Paper II.** [Statistical Mechanics of Configuration Space](paper/ConfigurationStatisticalMechanics.pdf) develops continuous crystallization, law identifiability and competition, critical fluctuations, sparse thresholds, and heterogeneous Fourier-flow selection. [Zenodo DOI](https://doi.org/10.5281/zenodo.25026113) · [LaTeX](paper/ConfigurationStatisticalMechanics.tex)
- **Monograph.** [The Structure of Possible Worlds](paper/TongWorld.pdf) connects the foundations and statistical results to multiscale reductions, relational homology, observers, and conditional geometric, quantum and gravitational reconstructions. [Zenodo DOI](https://doi.org/10.5281/zenodo.25026294) · [LaTeX](paper/TongWorld.tex)
- **Lean 4 library.** The [Lean sources](TongWorld/) verify statements under the hypotheses in their declarations. [Formalization guide](docs/RESEARCH_NOTES.md#reading-the-verification-results) · [Axiom audit](Audit.lean)

The [release archive](paper/archive/) preserves earlier manuscripts. The [research notes](docs/RESEARCH_NOTES.md) collect the assumptions, worked examples, open problems and third-party proof credits. The [previous documentation](https://github.com/tongmd/tongWorld/tree/35f699f89d3e15f0c5116a6e098aeb932b28dd57/docs) records the earlier release.

## Computational Crystallization Theorem

Finite-alphabet fixed-point memory is bounded by the feedback vertex number. A packing of disjoint cycles gives independent symbols in the fixed-state set. With a positive edge cost and a hard memory demand, the minimal loopless architectures are isolated reciprocal latches. In the tournament task, consistency selects cyclic triples within a total condensation order. Their exact hard-trimer partition function gives the cubic equation of state. A sparse ternary filtration yields cyclic coarse graphs at successive thresholds in one graph.

[Lean theorem module](TongWorld/ComputationalCrystallization.lean) · [Crystallization results](experiments/crystallization_results.json) · [Experiment driver](scripts/run_crystallization_experiments.py).

## Full tournament critical window

With zero repair budget and zero memory weight, the companion paper proves that the full tournament posterior has a sharp DAG threshold at $2n^3\log n$. At offset $2n^3t$, the non-modular posterior vanishes, the trimer count converges to $\operatorname{Poisson}(e^{-t}/3)$, and the DAG probability tends to $\exp(-e^{-t}/3)$. [ExactCriticalWindow](TongWorld/ExactCriticalWindow.lean) checks the Landau span identity, the finite span estimates and the modular partition-function limit. The renewal over all tournaments and its application to the full posterior are proved in the manuscript, not in Lean.

The standalone paper connects **Operational Observer Selection** and **Computational Universality** through the effective cycle penalty $1-B_\alpha$. For a fixed finite transitive action and observer exponent $\alpha<1$, the full-tournament Poisson window is centered at $N_c=n^3\log n/(1-B_\alpha)$, which diverges as $(1-\alpha)^{-1}$ with coefficient set by the Burnside relative entropy. The [Lean module](TongWorld/UnifiedCriticalWindow.lean) checks the divergence, the neutral-score derivative and conditional renewal estimates. The paper proves the tournament-specific renewal and large-component estimates. [Figure 5](paper/figures/fig5_observer_measure_universality.pdf) compares the exact six-vertex curves with the limiting law.

The [critical-window figure](paper/figures/fig2_statmech_eos_scaling.pdf) distinguishes full censuses from larger modular-only curves. The exact census checks the score identity on every six-vertex tournament; the largest ratio of span to cyclic triangles is $2$ overall and $13/8$ among strongly connected tournaments.

## Order selection theorem

The focused paper and Section 5 of the monograph prove a finite mechanism for common dependency order. The ensemble contains every tournament on n vertices. Independent local Boolean tasks must be satisfied with a freshly sampled intervention budget. Ordered worlds need no repair; every cyclic world has failure probability at least q₀/(8n³), where q₀ is the chance of zero budget. Conditioning on N successful tasks gives

$$
P(\mathrm{ordered}\mid\mathrm{successes})\geq
\frac{n!}{n!+(2^{\binom n2}-n!)(1-q_0/(8n^3))^N}.
$$

The posterior tends to one at fixed n. On sparse graphs the selected class is the set of DAGs. Disjoint triangles strengthen the certified elimination rate, and the uniform tournament prior admits an explicit O(n⁵) sufficient sample size at fixed budget mass and target error. Conditioning on a failure fraction below the one-task gap preserves exponential concentration. Shared budgets, full budgets and all-copy rules give explicit controls.

[中文证明说明](docs/RESEARCH_NOTES.md#finite-task-example) · [Main formal theorem](TongWorld/TemporalSelectionMain.lean) · [Operational model](TongWorld/TemporalSelectionModel.lean) · [Robustness](TongWorld/TemporalSelectionRobustness.lean) · [Shared-budget counterexample](TongWorld/SharedBudgetControl.lean).

## Verification status

**1,539 public theorems across 188 Lean 4 modules.** The kernel audit covers **4,131 theorem declarations** within **5,230 safe declarations**, with zero proof placeholders and zero custom axioms.

Hierarchical pattern selection couples local consistency to autonomous
Boolean memory. The guaranteed budget bounds the maximum number of
vertex-disjoint cycles in the selected worlds. Their strongly connected
components carry a canonical partial order. The [six-vertex census](experiments/hierarchical_selection_results.json)
distinguishes one-clamp feedback sets from the larger class selected by
a one-clamp operational floor. The [phase diagram](paper/figures/hierarchical_phase_diagram.pdf)
and its [driver](scripts/run_hierarchical_selection_experiments.py) are included.

Positive zero-budget mass yields an exact one-bit memory phase transition.
With zero budget, the transition extends to multiple bits. The selected
modular tournaments have disjoint cyclic triples and a total
condensation order of depth $n-2m$. Graded memory weights can grow both the
number of modules and the order depth while the modular posterior tends
to one along a polynomial episode schedule. A single monotone filtration
can merge SCCs across scales. From a tournament base layer, a second
cyclic quotient requires reciprocal edges.
The [exact census](experiments/modular_hierarchy_results.json) covers all
32,768 six-vertex tournaments. [Four-panel figure](paper/figures/modular_hierarchy_phase_transition.pdf).

The formal library covers finite and continuous probability, clocks and causal geometry, spectral operators with explicit unbounded domains, quantum information, and actual field and metric actions. The [build report](docs/verification/current-build.json) gives the checked declaration counts, exact source hashes and complete axiom output. The [source inventory](docs/theorem-inventory.json) lists each checked public declaration. The general measurement theorem in the observer paper has an analytic proof.

The major continuous chains now include the ergodic clock limit, Gaussian normalizers and moments, heat resolvents, spectral logarithm and strong evolution, actual recursive random-access channels, mixed-state storage bounds, field stationarity, and the Einstein–Hilbert equation with the stated matter-action convention. The [theorem explorer](https://world.stonezhang.com/#theorems) links declarations to their source lines.

The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats the Lean and paper checks on every push. The source inventory checks module and public-theorem coverage. The kernel scan traverses every safe project declaration, including private and generated proofs and unused definitions, and rejects unapproved axioms. The complete run also checks its proof-input hashes.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. From the project root:

```sh
git clone https://github.com/tongmd/tongWorld.git
cd tongWorld
lake exe cache get
make check
```

Run `make lean` or `make paper` independently. The Lean target builds every module and writes public and kernel reports to `build/axioms.log` and `build/kernel-audit.log`, with the exact inputs in `build/proof-source-hashes.json`. The LaTeX target builds all four active manuscripts in `build/latex-intermediates/`. It copies the four active PDFs to `paper/`. The original releases are indexed in the archive. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies; keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

The CI workflow checks Lean and the four active manuscripts, uploads the PDFs and audit logs, and repeats the law selection, complete derivation and Phase V drivers for hash verification. Do not infer proof validity from the presence of a file or a CI configuration.

Reproduce the [numerical results](experiments/order_selection_results.json) and [vector figures](paper/figures/order_selection_experiments.pdf) with Python 3, NumPy, and Matplotlib.

```sh
python3 scripts/run_crystallization_experiments.py
python3 scripts/run_order_selection_experiments.py
python3 scripts/run_hierarchical_selection_experiments.py
python3 scripts/run_modular_hierarchy_experiments.py
```

Run the exact observer checks with Python 3.10 or newer. The larger numerical studies also use NumPy, SciPy and Matplotlib.

```sh
python3 scripts/check_observer_small_arrays.py
python3 scripts/run_observer_constraints_experiments.py
python3 scripts/run_observer_controls.py
```

## Scope

The library certifies mathematical consequences of explicit hypotheses. Extension of the finite intervention result to physical clocks, continuum emergence, operational interpretation and gravitational dominance remain physical research questions. Named external background results, including full quantum-field reconstruction and curved-manifold heat coefficients, are identified separately from the proofs supplied here. Local action stationarity and its Einstein equation are checked under the stated regularity and boundary assumptions.

See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for Apache-2.0 terms. [NOTICE](NOTICE) points to the retained third-party attributions.
