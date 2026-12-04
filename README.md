# TongWorld

[![Verify TongWorld](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

Tong Zhang studies order, effective scales, and variational structure in static configuration ensembles.

- **Focused paper.** [The Emergence of Order and Complexity from Computational Constraints](paper/OrderSelection.pdf) is the entry point for mathematics, computer science, and physics readers. It develops the finite intervention model, proofs, negative controls, and reproducible experiments. [LaTeX source](paper/OrderSelection.tex).
- **Multiscale variational paper.** [The Emergence of Renormalization and Variational Principles from Multiscale Configuration Selection](paper/MultiscaleVariational.pdf) develops the continuous circle transition, Gaussian spectral renormalization, and exact conditional Gibbs reduction. [LaTeX source](paper/MultiscaleVariational.tex) · [Results](experiments/multiscale_variational_results.json) · [Experiment driver](scripts/run_multiscale_variational_experiments.py).
- **Law-selection paper.** [The Statistical Emergence of Physical Laws from Configuration Space](paper/LawSelection.pdf) develops prior identifiability, Fourier law selection, continuous noise and cutoff limits, the critical radial law, sparse Bethe thresholds, a Witten operator on the internal circle, and finite observer-weighted reconstruction. [LaTeX source](paper/LawSelection.tex) · [Results](experiments/law_selection_results.json) · [Experiment driver](scripts/run_law_selection_experiments.py) · [Figure 6 data](experiments/complete_derivation_results.json) · [Figure 6 driver](scripts/run_complete_derivation_experiments.py).
- **Working monograph.** [TongWorld: A Computational and Anthropic Framework for Emergent Physics](paper/TongWorld.pdf) develops the wider research program on observer selection, clocks, causal geometry, and conditional quantum and gravitational reconstruction. [LaTeX source](paper/TongWorld.tex).
- **Lean 4 library.** The [Lean sources](TongWorld/) cover order selection and the monograph's mathematical physics. [Formalization coverage](docs/FORMALIZATION.md) · [Axiom audit](Audit.lean).

The [foundational assumptions audit](docs/FOUNDATIONAL_ASSUMPTIONS.md), [novelty audit](docs/NOVELTY_AUDIT.md), and [research roadmap](docs/RESEARCH_ROADMAP.md) trace the premises, literature, and open problems across the four manuscripts.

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

[中文证明说明](docs/ORDER_SELECTION.zh.md) · [Main formal theorem](TongWorld/TemporalSelectionMain.lean) · [Operational model](TongWorld/TemporalSelectionModel.lean) · [Robustness](TongWorld/TemporalSelectionRobustness.lean) · [Shared-budget counterexample](TongWorld/SharedBudgetControl.lean).

## Verification status

**1,410 public theorems across 175 modules.** The kernel audit covers **3,783 theorem declarations** within **4,792 safe declarations**, with zero proof placeholders and zero custom axioms.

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

The formal library covers finite and continuous probability, clocks and causal geometry, spectral operators with explicit unbounded domains, quantum information, and actual field and metric actions. The [build report](docs/BUILD_STATUS.md) gives the checked declaration counts, exact source hashes and complete axiom output. The [claim ledger](paper/PROOF_SKELETON.md) states each mathematical result's scope and physical premises.

The major continuous chains now include the ergodic clock limit, Gaussian normalizers and moments, heat resolvents, spectral logarithm and strong evolution, actual recursive random-access channels, mixed-state storage bounds, field stationarity, and the Einstein–Hilbert equation with the stated matter-action convention. The [coverage document](docs/FORMALIZATION.md) links these constructions to their source modules.

The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats the Lean and paper checks on every push. The source inventory checks module and public-theorem coverage. The kernel scan traverses every safe project declaration, including private and generated proofs and unused definitions, and rejects unapproved axioms. The complete run also checks its proof-input hashes.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. From the project root:

```sh
git clone https://github.com/tongmd/tongWorld.git
cd tongWorld
lake exe cache get
make check
```

Run `make lean` or `make paper` independently. The Lean target builds every module and writes public and kernel reports to `build/axioms.log` and `build/kernel-audit.log`, with the exact inputs in `build/proof-source-hashes.json`. The LaTeX target builds all four manuscripts in `build/latex-intermediates/`. It copies the law-selection paper and monograph to `paper/` and preserves the released order-selection and multiscale PDFs when present. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies; keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

The CI workflow checks Lean and all four manuscripts and uploads the PDFs, both axiom reports and source hashes. Do not infer proof validity from the presence of a file or a CI configuration.

Reproduce the [numerical results](experiments/order_selection_results.json) and [vector figures](paper/figures/order_selection_experiments.pdf) with Python 3, NumPy, and Matplotlib.

```sh
python3 scripts/run_crystallization_experiments.py
python3 scripts/run_order_selection_experiments.py
python3 scripts/run_hierarchical_selection_experiments.py
python3 scripts/run_modular_hierarchy_experiments.py
```

## Scope

The library certifies mathematical consequences of explicit hypotheses. Extension of the finite intervention result to physical clocks, continuum emergence, operational interpretation and gravitational dominance remain physical research questions. Named external background results, including full quantum-field reconstruction and curved-manifold heat coefficients, are identified separately from the proofs supplied here. Local action stationarity and its Einstein equation are checked under the ledger’s precise regularity and boundary assumptions.

See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for Apache-2.0 terms. [NOTICE](NOTICE) points to the retained third-party attributions.
