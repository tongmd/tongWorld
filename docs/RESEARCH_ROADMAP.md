# Research roadmap

## Reduced assumptions

The program now has a graph-based intervention branch and a graph-free continuous branch. Their conclusions depend on different inputs. Extending one branch does not eliminate the premises of the other.

| Work | Assumption reduced | Residual input |
|---|---|---|
| Established order-selection work | Complete tournaments are unnecessary for the basic DAG preference. Exact all-success conditioning can be weakened to a failure fraction below the gap. The observer-dependent cycle penalty links fixed transitive actions, $\alpha<1$, and the exact critical window near neutrality. | Positive DAG mass, independent sampled episodes in the product likelihood, an incompatible cycle task with limited repair, and tournament-specific structure for the full Poisson limit. |
| Established multiscale work | Continuous circle selection dispenses with a finite program vocabulary and explicit graph. Gaussian pruning needs no planted tree when the spectrum has a closing gap. Exact conditional Gibbs reduction replaces heuristic use of local variational choices. | Product reference and compatibility family for the circle. Gaussian channel, relevance target and spectral law for pruning. Fixed maps and positive Gibbs data for the variational tower. |
| Phase 1 formalization | Replaces a single fixed harmonic by a Fourier simplex. Replaces exact prior weights in rate comparisons by uniform subextensive log-density control. Reduces universal observer-weight preservation to a matrix condition. | Compatibility and admissible coefficients, positivity and common support for the rate comparison, and a supplied finite reflection for the matrix classification. |
| Phase 2 numerical controls | Replaces dependence on naive Haar sampling with exact moment polynomials, radial quadrature and tilted sampling. Adds graph-law, prior, hierarchy and clock controls. | Model inputs and finite simulation sizes, an explicit graph law for the quenched tests, and controlled record channels. |
| Phase 3 analytic synthesis | Supplies continuous uniform concentration for fixed-harmonic noise odds and proves the critical radial distribution, including moment convergence. Gives cutoff-dependent bounds and a strict matched Jensen comparison at the recorded high-density graph points. | The ordered product-circle input for the noise window, pure Haar harmonic for the critical fluctuation law, and a known fixed-edge sampling law for Jensen. |
| Continuous noise and cutoff | Lean checks the derivative, density comparison, uniform convergence and joint odds regimes directly on $(S^1)^n$, plus three UV cutoff results. | The ordered-window limit uses analytic concentration at unit attenuation. The critical theta-series theorem restricts cutoff growth. |
| Critical fluctuations | Lean checks the Bessel and Cramér estimates, window exponent and radial moments. | The weak and moment limit uses analytic Kluyver and tilted Fourier inversion under the pure Haar harmonic. |
| Sparse quenched graphs | Lean checks tree neutrality, cycle weights, exact path correlations, strict matched Jensen for $G(n,3)$, and the exact Poisson versus regular Bethe thresholds. | The branching law enters the susceptibility. The sparse thermodynamic free-energy limit remains open. |
| Localized compatibility | Lean checks the exchangeable obstruction and the Witten conjugation, explicit potential and ground state. Shrinking localized kernels yield a continuum operator without a lattice on the labels. | The metric on the internal $S^1$, kernel bandwidth and diffusion-map sampling assumptions enter the continuum identification. |
| Observer-weighted finite OS | Lean checks the complete quotient, local transfer semigroup and positive-spectrum unitary reconstruction. A cross-time counterexample preserves cut positivity and breaks composition. | A supplied reflection and transfer, a fixed time-local record likelihood, and positive spectral support for the logarithm. |

## Failed approaches and hard obstructions

| Attempt | Established obstruction | Scope |
|---|---|---|
| Derive independence from a uniform marginal, global rotation symmetry, exchangeability and projectivity | Model A and Model B agree on those properties. The latent-angle mixture has positive limiting nematic order at positive field. | Lean-checked explicit counterexample. |
| Assume any small-looking prior change is harmless | The rate theorem needs a uniformly subextensive log ratio. Extensive reweighting can flip strictly preferred phases. Subextensive factors can still split ties. | Lean finite-space theorem and counterexample. |
| Normalize each law's configuration weight and infer it from integrated evidence | Integration returns one for every normalized conditional. The law marginal stays at its prior. Conditioning on an observed $X$ can still distinguish laws. | Lean normalization identity and Bayes calculation. |
| Choose a unique noiseless pure harmonic using its volume | Every pure harmonic has identical Haar partition function at every finite size. Joint variational selection of vertices leaves a frequency degeneracy. | Lean exact equality. The same multiplication argument applies on a fixed graph. |
| Generalize the ordered phase to coefficients of either sign | The single negative mode rewards low squared amplitude and its variational objective is strictly worse for positive amplitude. | Lean anti-alignment control. Spatial antiferromagnetic phases are outside the model. |
| Infer concentration at growing cutoff from pairwise odds | In the weak-noise window an increasing set of modes has comparable volume. Even in a strong fixed-mode discrimination regime an unrestricted cutoff can overwhelm the best mode. | Lean cutoff theorems and finite cutoff examples. |
| Verify noiseless partitions by raw Haar sampling | At $n=32$ the ESS falls to 1.9–10.2 out of 50,000. | Numerical estimator failure. Exact moments, Kluyver quadrature and importance sampling support the partition analysis. |
| Infer quenched threshold or magnetization ordering from Jensen | The same-ensemble annealed log-partition strictly exceeds the quenched average at the recorded $M/n=4$ sizes. The comparator gaps 0.04855 and 0.03821 compare different samplers. The sampled quenched graphs have higher mean-squared order across the tested grid. | Analytic strictness and finite estimates. No delayed quenched ordering appears in this finite comparison. |
| Obtain local heat flow from fixed finite Fourier rank | All higher angular modes vanish. The heat semigroup of a local circle Laplacian has nonzero eigenvalues there and continuity at time zero requires recovering those modes. | Lean high-mode annihilation and an analytic operator obstruction. |
| Infer neighborhood geometry or a scale hierarchy from isotropic all-to-all interactions | Invariant site two-point functions have a single contrast eigenvalue. Block averaging can contract variance with no scale-dependent details. | Lean flat-contrast theorem and numerical comparison with planted block structure. A theorem about all possible random symmetry breaking remains open. |
| Choose the best coarse branch or map at the current step | Myopic optimizers can lose the terminal relevance or free-energy optimum even when fixed-map Gibbs reduction is exact. | Lean counterexamples in `MultiscaleVariationalRG`. |
| Interpret rank-one record response as an oriented physical clock | Singular values are invariant to permutation of states. Nested precedence enters through inclusion of recorded events. | Operational statement and controls. Proper-time calibration and causal identification remain open. |
| Preserve reflection positivity with arbitrary positive likelihoods | Off-diagonal conditioning gives a negative reflected norm. Universal preservation requires PSD weights, with entrywise nonnegativity and positive mass for probabilistic normalization. | Lean finite real matrix result. |
| Infer a semigroup from positivity of each cross-time cut | A two-state observer leaves both cuts PSD and gives a Frobenius composition defect of $1/\sqrt{2}$. | Lean verifies the PSD counterexample and the manuscript computes the defect. |
| Obtain time or dynamics by unconstrained extrapolation of finite selection | Shared budgets break product evidence. Full budgets and all-copy rules remove the operational cycle deficit. Neutral rule families can have topology-independent averaged fixed-point counts. Positive Euclidean aggregation yields free-energy minimization or its Bellman limit. | Exact discrete controls and conditional variational identities. A Lorentzian stationary action needs an independently justified reconstruction. |

Sources and scope appear in the [assumptions audit](FOUNDATIONAL_ASSUMPTIONS.md), [formalization guide](FORMALIZATION.md), [original experiment results](../experiments/law_selection_results.json), and [Figure 6 data](../experiments/complete_derivation_results.json).

## Unresolved conjectures

### Sparse quenched critical point

For $G(n,M)$ with $M=\lfloor\gamma n\rfloor$ and fixed edge kernel, establish the limit of the quenched intensive log-partition and the onset of a macroscopic order parameter. Define ordering by a small aligning field taken to zero after the thermodynamic limit, and relate it to zero-field squared order. The tree row identity does not settle this. The proved Bethe susceptibility criterion gives $\gamma_c=1/b$ on the local Poisson tree. Establishing the finite-graph thermodynamic transition requires error control, a global branch comparison, and control of sparse cycles and atypical components. Compare matched graph ensembles and specify which observables are held fixed.

### Endogenous spatial locality and metric dimension

Construct an exchangeable microscopic ensemble in which a typical selected configuration induces a random graph or metric with finite local complexity and a nontrivial scaling limit. Derive adjacency from independently defined relational data. Show that order and locality hold at the level of typical configurations rather than only in an averaged covariance. Localized diffusion maps give a Witten operator using the supplied spin circle. Extending this construction to locality without a pre-given manifold requires a microscopic relation that identifies neighbors among the sites.

### Continuum reflection and Lorentzian dynamics

After a candidate local limit is specified, establish consistent Schwinger functions and a reflection or time translation arising from the limit. Show convergence on positive-time observables, the required Euclidean covariance and regularity, and continuity of reconstructed transfers. Then identify a Lorentzian dynamics and independently derive any proposed stationary action. A finite PSD sandwich is a component of this program. No current result provides the full Osterwalder–Schrader axioms or Einstein dynamics from configuration selection.

### Non-circular empirical discriminators

Calibrate candidate interactions, priors and observer channels on independently defined variables. Use a held-out observable on which distinct ensemble mechanisms disagree, with a falsification criterion set before estimation. Prior equivalence at speed $n$ does not ensure equivalent finite-size predictions. Synthetic model discrimination and empirical tests of physical spacetime are distinct milestones.

## The next decisive mathematical problem

**Prove an endogenous local continuum limit from a permutation-invariant configuration law.** Start with labeled sites carrying only internal variables and a permutation-invariant compatibility or record rule. Specify an equivariant, data-driven construction of local observables and an associated random Dirichlet form. Show that the selected law concentrates, modulo relabeling, on a nondegenerate scaling regime where rescaled forms converge to a strongly local form on a metric-measure space with stable finite dimension. A tractable target is Mosco convergence under a suitable changing-space identification, with convergence of the heat semigroups and a nonconstant local dispersion relation. The admissible configurations, compatibility and observation rule must be fixed independently of the target metric. Use exchangeable and rewired controls with the same coarse one-point statistics to require additional relational evidence for locality.

This theorem would produce actual locality and a candidate continuum on which reflection, causality and effective field equations could be asked as mathematical questions. A complementary impossibility result under a sharp invariance or rank condition would identify the minimum additional relation or prior required. These alternatives focus the program on the first physical premise that the present spin and graph models leave external.

## Phase V follow-up

A shared law label can be removed in the heterogeneous model, and exact
Fourier conservation then reveals which motifs correlate labels. A dense
independent-bubble transition leaves the sparse interacting comparison model
open. The joint critical window leaves open a uniform analysis as the
candidate spectrum grows. Rank blindness and the phase-information
obstruction require any proposed topological selector to use observables
sensitive to supports, quantum phase and protection. The finite persistent
record construction motivates a dilation criterion for more general PSD
observed cuts. These are separate proof obligations for physical reconstruction.

The formal baseline comprises 181 Lean 4 modules, 1,464 public theorems,
4,007 kernel theorem declarations and 5,078 safe declarations, with zero
`sorry` and zero custom axioms.

## Canonical manuscripts and audits

[Paper I](../paper/OrderSelection.pdf) ·
[Paper II](../paper/ConfigurationStatisticalMechanics.pdf) ·
[Monograph](../paper/TongWorld.pdf) ·
[Release archive](../paper/archive/) ·
[Insight ledger](INSIGHT_LEDGER.md) ·
[Migration map](MANUSCRIPT_MIGRATION.md) ·
[Topological selection audit](TOPOLOGICAL_SELECTION_AUDIT.md)
