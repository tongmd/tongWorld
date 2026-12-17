# Examples and results

[Project home](../README.md) · [Research notes](RESEARCH_NOTES.md)

- [Try the observer test](#try-the-observer-test)
- [Phase transitions and quantum states](#phase-transitions-and-quantum-states)
- [Order selection theorem](#order-selection-theorem)
- [Full tournament critical window](#full-tournament-critical-window)
- [Computational Crystallization Theorem](#computational-crystallization-theorem)
- [Memory and modular hierarchy](#memory-and-modular-hierarchy)
- [Papers and formalization](#papers-and-formalization)

## Try the observer test

Measure the same sample under four conditions. All four readings lie within the instrument tolerance of a single value. How likely is a second sample to pass the same test?

The [interactive study](https://world.stonezhang.com/#tab-observer) lets you change the readings and tolerance. Under independent uniform readings on $[0,1]$, a tolerance of $0.15$ allows a range of $0.30$. This occurs with probability $4(0.30)^3-3(0.30)^4=0.0837$.

Now let a fair coin choose between uniform sampling and uniform sampling restricted to passing records. A fresh coin for each sample leaves the next pass probability at 54.185%. With one coin shared by the two samples, a first pass raises it to about 92.9%. Both experiments give exactly the same distribution for the first record.

For categorical readings, vary the number of outcomes independently of the number of profiles the observer can store. With three possible readings per cell and two available profiles, 4,941 of the 531,441 possible three-by-four records pass. [Exact calculation](../paper/derivations/observer-general.tex) · [Reproduce the counts](../scripts/check_observer_small_arrays.py)

## Phase transitions and quantum states

### Crystallization on (S¹)ⁿ

![Circle phases, their resultant, and the free-energy minimum across the continuous transition](../assets/animations/crystallization_phase_transition.gif)

The von Mises sample follows the equilibrium tilt while the free-energy minimum leaves zero at $\gamma=1$, where the critical radial exponent has quartic stiffness $3/4$. [Paper II](../paper/ConfigurationStatisticalMechanics.pdf#page=9) · [Circle crystallization](../TongWorld/ConfigurationSpaceCrystallization.lean) · [Critical fluctuations](../TongWorld/CriticalFluctuations.lean)

### Collective Law Agreement

![Four-law interface network beside the equilibrium dominant-law fraction](../assets/animations/heterogeneous_law_unification.gif)

Independent bubbles induce the dense Potts coupling, with a dominant-fraction jump from $1/4$ to $3/4$ at $\gamma_c=3\log 3/\log(1+0.9^2/2)\approx9.69$. [Paper II §9](../paper/ConfigurationStatisticalMechanics.pdf#page=24) · [Law unification](../TongWorld/HeterogeneousLawUnification.lean)

### Confinement and Phase

![Witten potential and ground state beside plaquette states with equal diagonal probabilities and opposite flip signs](../assets/animations/witten_and_topological_phase.gif)

The von Mises density gives the Witten ground state $\sqrt{\rho_h}$, and the two loop witnesses have identical diagonal weights and opposite flip eigenvalues. [Monograph on localization](../paper/TongWorld.pdf#page=46) · [Monograph on phase](../paper/TongWorld.pdf#page=66) · [Witten conjugation](../TongWorld/EndogenousGeometryAndOS.lean) · [Phase witness](../TongWorld/QuantumPhaseIdentifiability.lean)

## Order selection theorem

The focused paper and Section 7 of the monograph prove a finite mechanism for common dependency order. The prior is uniform on all tournaments on $n$ vertices. Independent local Boolean tasks must be satisfied with a freshly sampled intervention budget. Ordered worlds need no repair; every cyclic world has failure probability at least q₀/(8n³), where q₀ is the chance of zero budget. Conditioning on N successful tasks gives

$$
P(\mathrm{ordered}\mid\mathrm{successes})\geq
\frac{n!}{n!+(2^{\binom n2}-n!)(1-q_0/(8n^3))^N}.
$$

For $q_0>0$ the posterior tends to one at fixed $n$. On sparse graphs the selected class is the set of DAGs. Disjoint triangles strengthen the certified elimination rate, and the uniform tournament prior admits an explicit O(n⁵) sufficient sample size at fixed budget mass and target error. Conditioning on a failure fraction below the one-task gap preserves exponential concentration. Shared budgets, full budgets and all-copy rules give explicit controls.

[中文证明说明](RESEARCH_NOTES.md#finite-task-example) · [Main formal theorem](../TongWorld/TemporalSelectionMain.lean) · [Operational model](../TongWorld/TemporalSelectionModel.lean) · [Robustness](../TongWorld/TemporalSelectionRobustness.lean) · [Shared-budget counterexample](../TongWorld/SharedBudgetControl.lean).

## Full tournament critical window

Start with a uniform prior on labelled tournaments. Condition on success in independent signed single-parent tasks with zero repair budget. Take $N=\lfloor 2n^3(\log n+t)\rfloor$ and no memory weight. The probability of an acyclic tournament tends to $\exp(-e^{-t}/3)$. The number of three-vertex strong components converges in total variation to $\operatorname{Poisson}(e^{-t}/3)$. The [Boolean experiment](../TongWorld/SignedTournamentWindow.lean), [labelled recurrence](../TongWorld/TournamentWindow.lean), [large-component bound](../TongWorld/StrongComponentTail.lean) and [event probabilities](../TongWorld/TournamentPosterior.lean) are checked together.

For a finite transitive action on at least two symbols, the exact penalty is $\kappa_n=1-B_{\alpha_n}$ for $\alpha_n<1$. The [action theorem](../TongWorld/SharpTournamentWindow.lean) allows varying exponents. [Fallible records](../TongWorld/NoisyTournamentWindow.lean) multiply the penalty in the episode scale by the recording contrast. [First-order calibration](../TongWorld/BurnsideDrift.lean) can move the Poisson window when the exponent approaches neutrality.

The [critical-window figure](../paper/figures/fig2_statmech_eos_scaling.pdf) distinguishes full censuses from larger modular-only curves. The exact census checks the score identity on every six-vertex tournament; the largest ratio of span to cyclic triangles is $2$ overall and $13/8$ among strongly connected tournaments.

## Computational Crystallization Theorem

Finite-alphabet fixed-point memory is bounded by the feedback vertex number. A packing of disjoint cycles gives independent symbols in the fixed-state set. With a positive edge cost and a hard memory demand, the minimal loopless architectures are isolated reciprocal latches. In the tournament task, consistency selects cyclic triples within a total condensation order. Their exact hard-trimer partition function gives the cubic equation of state. A sparse ternary filtration yields cyclic coarse graphs at successive thresholds in one graph.

[Lean theorem module](../TongWorld/ComputationalCrystallization.lean) · [Crystallization results](../experiments/crystallization_results.json) · [Experiment driver](../scripts/run_crystallization_experiments.py).

## Memory and modular hierarchy

Hierarchical pattern selection couples local consistency to autonomous
Boolean memory. The guaranteed budget bounds the maximum number of
vertex-disjoint cycles in the selected worlds. Their strongly connected
components carry a canonical partial order. The [six-vertex census](../experiments/hierarchical_selection_results.json)
distinguishes one-clamp feedback sets from the larger class selected by
a one-clamp operational floor. The [phase diagram](../paper/figures/hierarchical_phase_diagram.pdf)
and its [driver](../scripts/run_hierarchical_selection_experiments.py) are included.

Positive zero-budget mass yields an exact one-bit memory phase transition.
With zero budget, the transition extends to multiple bits. The selected
modular tournaments have disjoint cyclic triples and a total
condensation order of depth $n-2m$. Graded memory weights can grow both the
number of modules and the order depth while the modular posterior tends
to one along a polynomial episode schedule. A single monotone filtration
can merge SCCs across scales. From a tournament base layer, a second
cyclic quotient requires reciprocal edges.
The [exact census](../experiments/modular_hierarchy_results.json) covers all
32,768 six-vertex tournaments. [Four-panel figure](../paper/figures/modular_hierarchy_phase_transition.pdf).

## Papers and formalization

- **Observer constraints.** [Posterior Prediction under Empirical Distortion Constraints](../paper/ObserverConstraints.pdf) proves a finite bound and limiting posterior for general observations under bounded loss. It develops sharper bounds for binary responses. [LaTeX](../paper/ObserverConstraints.tex) · [General measurement theorem](../paper/derivations/observer-general.tex)
- **Paper I.** [Poisson Limits for Cyclic Components in Conditioned Tournaments](../paper/OrderSelection.pdf) develops finite operational order selection, autonomous memory, modular architecture, and the full tournament Poisson window. [Earlier version on Zenodo](https://doi.org/10.5281/zenodo.25026111) · [LaTeX](../paper/OrderSelection.tex)
- **Paper II.** [Phase Transitions and Fourier Mode Selection on the Torus](../paper/ConfigurationStatisticalMechanics.pdf) develops continuous crystallization, law identifiability and competition, critical fluctuations, sparse thresholds, and heterogeneous Fourier-flow selection. [Earlier version on Zenodo](https://doi.org/10.5281/zenodo.25026113) · [LaTeX](../paper/ConfigurationStatisticalMechanics.tex)
- **Monograph.** [Selection and Reconstruction in Random Constraint Systems](../paper/TongWorld.pdf) connects the foundations and statistical results to multiscale reductions, relational homology, observers, and conditional geometric, quantum and gravitational reconstructions. [Earlier version on Zenodo](https://doi.org/10.5281/zenodo.25026294) · [LaTeX](../paper/TongWorld.tex)
- **Lean 4 library.** The [Lean sources](../TongWorld/) verify statements under the hypotheses in their declarations. [Formalization guide](RESEARCH_NOTES.md#reading-the-verification-results) · [Axiom audit](../Audit.lean)

The [release archive](../paper/archive/) preserves earlier manuscripts. The [research notes](RESEARCH_NOTES.md) collect the assumptions, worked examples, open problems and third-party proof credits. The [previous documentation](https://github.com/tongmd/tongWorld/tree/35f699f89d3e15f0c5116a6e098aeb932b28dd57/docs) records the earlier release.
