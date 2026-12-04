# Foundational assumptions audit

TongWorld proves which structures win specified statistical competitions. Each of the three canonical manuscripts defines the competition before drawing a conclusion. An ensemble, sampling law, success event, coefficient class, or geometric input that supplies the target structure cannot independently explain that structure. The [proof ledger](../paper/PROOF_SKELETON.md) records theorem-level premises. This audit follows those premises through the research program.

## Taxonomy

| Category | Inputs or findings | What they buy and what survives |
|---|---|---|
| **A. Primitive definitions** | Configuration $X\in(S^1)^n$, reference $\mu_n=\mu^{\otimes n}$ with normalized Haar $\mu$, empirical moments $m_j$, Fourier kernels $K_a$, repeated success weight $p_a(X)^N$, law prior $\nu$, finite reflection involution and reflected joint matrix $P$. | Defining these objects fixes the question. It gives no physical reason that nature samples them. Haar invariance on one coordinate and independence across coordinates are distinct premises. |
| **B. Mathematical assumptions tested or weakened** | Positive common weights and uniform log-density control $\delta_n=o(n)$, bounded continuous rewards for the Haar Laplace principle, a finite nonnegative simplex, Gaussian difference jitter with $b_j=e^{-j^2\sigma^2}$, ordered branch for the noise window, and unit-attenuation exponential concentration for the continuous noise window. | The product-circle Laplace principle yields exponential concentration at $b=1$. Lean derives uniform convergence for the continuous tilted statistic from that concentration. Subextensive prior changes preserve existing speed-$n$ rates but may change windows and tie-breaking. Positive jitter splits exact pure-mode degeneracy and yields a strict lowest-mode variational preference above its threshold. |
| **C. Physical postulates still external** | Why circle coordinates and product Haar, why independently resampled annealed pairs and $N\sim\gamma n$, why a nonnegative Fourier simplex, why Gaussian input error, why stable shared records or observer weights, and why any reflection or metric signature. | None follows from existence of observers. The selection model has no intrinsic geometry on indices. Euclidean positivity and Lorentzian evolution are different inputs and conclusions, with a scaling and reconstruction problem between them. |
| **D. Assumptions eliminated or weakened** | Continuous configurations replace a finite program or graph ontology in the circle branch. Fourier optimization replaces a single fixed compatibility. Uniform subextensive density control replaces exact reference weights at exponential scale. The discrete observer exponent $\alpha<1$ is integrated into the tournament critical-window analysis near neutrality. | These changes enlarge the class in which specific statements hold. The discrete neutral value $\alpha=1$ still has its own behavior, and the fixed-action tournament window retains its task law. Gaussian spectral pruning can dispense with a planted tree given a closing spectral edge gap. Exact Gibbs reduction still requires supplied coarse maps. |
| **E. Necessary conditions and no-go results** | Model A versus Model B, extensive-prior flip, marginal conditional-normalization cancellation, pure-harmonic degeneracy, single negative-mode anti-alignment, fixed-rank Fourier obstruction, non-PSD observer weighting, and cross-time semigroup failure. | Symmetry and projectivity fail to fix independent Haar. An extensive log reweighting can reverse a strict preference. Marginalizing normalized conditionals leaves the law prior, while a fixed observed $X$ can be informative. Noiseless product Haar ties pure harmonics at every finite size. The signed example suppresses its tested mode. Fixed rank loses modes required by local heat flow. PSD is necessary for preservation for every finite reflection-positive probability matrix. PSD at each cut can coexist with failure of the semigroup law. |

## Dependency audit by manuscript

### OrderSelection

- The ensemble supplies a graph family, finite alphabets, normalized distributions on local Boolean tasks, and a control budget. The independent episode law is what raises a one-task success probability to a power. Feasibility quantifies over repairs and satisfying assignments. It does not measure the runtime of a solver or establish a causal intervention in nature. [Operational model](../TongWorld/TemporalSelectionModel.lean)
- DAGs succeed by recursive evaluation. A directed cycle permits an incompatible signed-copy task when the budget can be zero. The posterior theorem needs positive DAG prior mass. Full budget and all-copy controls remove the selection gap, and a shared budget can break the independent-episode likelihood. Sparse graphs and heterogeneous priors extend the argument under explicit support assumptions. [Graph theorem](../TongWorld/GeneralGraphSelection.lean) · [Controls](../TongWorld/TemporalSelectionRobustness.lean) · [Shared budget](../TongWorld/SharedBudgetControl.lean)
- Tournament rigidity uses complete orientation, the exact score and SCC structure. Modular enumeration alone does not justify the full-ensemble Poisson window. The analytic renewal and large-SCC bounds supply that step. Observer reweighting uses a fixed finite transitive action, uniform rule randomness and its moment penalty. Near $\alpha=1$, entropy determines the divergence, and results at fixed $\alpha<1$ cannot simply be substituted at neutrality. [ExactCriticalWindow](../TongWorld/ExactCriticalWindow.lean) · [UnifiedCriticalWindow](../TongWorld/UnifiedCriticalWindow.lean)
- The memory and wiring conclusions assume autonomous fixed states, a finite alphabet, a hard memory constraint, and positive edge cost. The latch equality case and hard-trimer equation of state belong to those models. Hierarchical witnesses specify an edge architecture, and monotone inclusions restrict which cyclic quotient layers can coexist. [ComputationalCrystallization](../TongWorld/ComputationalCrystallization.lean) · [JointLimitAndStratifiedHierarchy](../TongWorld/JointLimitAndStratifiedHierarchy.lean)

### Continuous crystallization and multiscale reduction

- The circle threshold and square-root onset follow from a homogeneous logarithmic compatibility tilt and the entropy cost of a Fourier moment. Product Haar makes the entropy calculation possible and provides independently flippable signs in the nematic lift. Matching the variational and probabilistic limits uses large deviations. Potts and product-circle comparisons have their own mode and coexistence assumptions. [ConfigurationSpaceCrystallization](../TongWorld/ConfigurationSpaceCrystallization.lean)
- Gaussian relevance and compression presuppose the class of channels, joint Gaussian covariance, and a relevance target. Spectral pruning selects modes within this class. A closing power-law edge gap yields many pruning scales without a planted tree, whereas an exchangeable spectrum has a collective drop. A spectrum of canonical correlations does not supply distances on sites. [MultiscaleVariationalRG](../TongWorld/MultiscaleVariationalRG.lean)
- Finite block reductions require a fixed tower of surjections, a positive reference/Gibbs law where used, and exact marginal free energies. The KL chain rule supplies the conditional gaps. Approximate actions have additive errors in the proved regime. Choosing a branch or coarse map greedily can lose the terminal optimum. Shift equivariance and the quasi-arithmetic representation constrain the permissible aggregators. The Bellman limit is a positive-measure variational result. [Monograph Part III](../paper/TongWorld.pdf)

### Joint configuration and law selection

- The identifiability counterexample holds at every size with the same one-coordinate Haar marginal and distinct pair behavior. The analytic perturbation comparison extends the finite Lean odds bound by integrating a bounded likelihood ratio. The bound requires common event weights and common support up to null sets. Singular changes or perturbations of exponential size lie outside it. [FoundationalIdentifiability](../TongWorld/FoundationalIdentifiability.lean)
- The simplex proof combines a pointwise maximum, entropy minimization, and uniqueness of the largest mode of each Gibbs extremizer. It identifies variational maximizers. A distribution on laws and its support are needed to turn this into law odds. The normalization counterexample concerns marginal inference without observing $X$. The negative Fourier control covers the specified homogeneous anti-alignment model rather than antiferromagnets with spatial modes. [ConfigurationLawSelection](../TongWorld/ConfigurationLawSelection.lean)
- The ordered harmonic noise window and critical amplitude window have different premises. Lean proves the continuous attenuation derivative and uniform tilt limit from unit-attenuation exponential concentration, and checks the vanishing, exponential-overwhelm and critical theta-series cutoff results. The critical amplitude proof combines Lean-checked Bessel and Cramér expansions, exponent bounds and exact moments with analytic Kluyver and tilted Fourier inversion for full weak and moment convergence. [Continuous limits](../TongWorld/ContinuousLawSelectionLimits.lean) · [Critical fluctuations](../TongWorld/CriticalFluctuations.lean)
- The graph is an extra input to the quenched measure. Lean checks continuous tree neutrality, exact cycle partitions and pure-mode degeneracy, exact path correlations, graft invariance and the strict matched Jensen gap in $G(n,3)$. The Bethe linear instability uses the supplied excess branching factor. It agrees with the annealed threshold for Poisson branching and shifts by $1/2$ edges per vertex for regular branching. The sparse quenched thermodynamic free energy is open. [Quenched graphs](../TongWorld/QuenchedGraphSelection.lean)
- A fixed-rank Fourier kernel obstructs continuum heat flow. Localized weights on the supplied internal $S^1$ with shrinking scale and Coifman–Lafon $\alpha=1/2$ normalization instead yield a reversible diffusion generator. Lean verifies the Witten conjugation, effective potential and zero-energy ground state for the selected von Mises density. The resulting operator needs no lattice on the sample labels. [Geometry and OS](../TongWorld/EndogenousGeometryAndOS.lean)
- The finite OS quotient uses a supplied reflection and a PSD form. Repeating the same local record likelihood gives a PSD weighted transfer with exact composition. On positive spectral support the transfer defines a nonnegative Hamiltonian and a finite-dimensional unitary group. Lean checks the quotient, the spectral theorem construction with positive spectrum, and the cross-time counterexample where each cut remains PSD and composition fails. [Geometry and OS](../TongWorld/EndogenousGeometryAndOS.lean)

### Monograph and mathematical physics

| Branch | Load-bearing inputs | Proved conditional consequence and open identification |
|---|---|---|
| Observer and resource models | Prior, feasibility or observation channel, cost scale, operational budgets, independent or specified shared draws. | Posterior covariance, concentration and resource responses follow from these inputs. Inverse-weight realizability prevents inferring a unique mechanism from a posterior alone. |
| Records and clocks | Supplied dependency relations or calibrated response, shared rank-one structure, path consistency, independent or ergodic noise where used, and prescribed interventions. | Logical order, precision bounds, and conditional comparison of clock rates. A singular spectrum does not pick an orientation, unit, or physical duration. |
| Causal geometry and dimension | Local dependency graph or causal order, measure, regularity and coordinate hypotheses, lattice Laplacian or causal interval construction, and limiting assumptions. | Conditional order rigidity, volume scaling, response operators and dimension. The input lattice or causal cone supplies locality in these calculations. |
| Quantum and spectral construction | Positive reflection or transfer form, translation/semigroup assumptions, spectral and domain conditions, and stipulated measurement or information principles. | Hilbert reconstruction, spectral generator and unitary boundary identities, and conditional quantum constraints. The configuration ensemble supplies no general Born rule, interacting field theory, or unique quantum kinematics. |
| Classical fields and gravitation | Prescribed differentiable fields, (pseudo-)metric, local action, coefficients, smooth compact tests and boundary conditions. Induced-gravity discussions also require a regulator, heat expansion, and a local continuum. | Stationarity gives the equations of the posited actions. The observer ensemble has no derivation of the Einstein action, its coefficients, or diffeomorphism-invariant induced gravity. |
| Descriptions and universality | Choice of interpreter, coding weights, resource law, observer definition and regulator. | Coding invariance up to overhead is weaker than invariance of model probabilities. A universal continuum law across priors and observers remains conjectural. |

### Phase V assumptions

- The integer flow expansion integrates independent uniform angular variables
  with fixed edge labels. The Potts factorization uses fresh angles in each
  bubble and the threshold uses the dense normalized comparison action.
  Correlated checks and sparse comparison thermodynamics are separate problems.
- The joint critical window uses a fixed finite harmonic support, common noise
  scale and specified product reference. Convergence follows from analytic
  radial densities and Lean-checked exponent and partition implications.
- Incidence defines the constraint complex. Quantum coherence, locality,
  the code projector and defect energy require their own inputs. A signed
  two-loop witness proves phase ambiguity for classical measurements.
- A stationary law does not identify relaxation rates. The enlarged Markov
  transfer uses a persistent record and specified readouts to recover the
  two observed cuts. There is no general finite-dilation theorem here.

## Numerical evidence and limits

| Check | Evidence | Limit |
|---|---|---|
| Pure harmonics | At $n=32$, naive Haar Monte Carlo has ESS 1.9–10.2 out of 50,000. Exact moment expansion, Kluyver radial quadrature and importance sampling carry the partition-function checks. | Degenerate raw Haar weights cannot verify the identities. |
| Annealed versus quenched | For $G(n,M)$ at $M/n=4$, matched annealed dominance is strict by Jensen and a path-versus-triangle witness. The archived gaps 0.04855 and 0.03821 at $n=24,32$ use the with-replacement comparator. The matched AIS estimates are 0.000593 and 0.000436. | Sampled quenched mean-squared order exceeds the with-replacement comparator across the tested grid. These finite results do not show delayed quenched ordering or locate its threshold. |
| Hierarchy and clocks | Isotropic detail variances are flat across the tested contrasts. Hierarchical block effects and nested records produce structure in their respective controls. | The hierarchy and record inclusion were supplied. $R_{\mathrm{clock}}$ measures concentration of cross-covariance and is invariant under state permutations. |
| Reflection | Finite matrix eigenspectra check the Gram and off-diagonal cases. | Neither continuum convergence nor the full OS hypotheses are measured. |

The result files give estimators, settings and uncertainty summaries for sparse susceptibility, Witten spectra and finite transfer residuals. The formalization guide records the scope of each Lean, analytic and numerical result. [Original results](../experiments/law_selection_results.json) · [Figure 6 data](../experiments/complete_derivation_results.json) · [Formalization guide](FORMALIZATION.md)

## Source provenance

| Provenance | Lean modules | Upstream materials and trust |
|---|---|---|
| Atlas adaptation | `BirkhoffErgodic`, `BoundedSpectralMeasure` | `atlas-lean` at the recorded revision. The complete Apache-2.0 text and prefatory non-ML notice are retained. [Atlas metadata](../TongWorld/ThirdParty/Atlas-source.json) · [License and notice](../TongWorld/ThirdParty/Atlas-LICENSE) |
| Lattice-Probability adaptation and port support | `LatticeWalkKernel`, `LatticeWalkRecurrence`, `LatticeWalkAsymptotics`, `LatticeWalkTransience` | The transience module supplies TongWorld's finite-word interpretation and summability consequences for the port. The retained Apache-2.0 license and attribution accompany the recorded source revision and hashes. [Metadata](../TongWorld/ThirdParty/LatticeProbability-source.json) · [License](../TongWorld/ThirdParty/LatticeProbability-LICENSE) · [Notice](../TongWorld/ThirdParty/LatticeProbability-NOTICE) |
| Original TongWorld | Project-authored modules, including `ComputationalCrystallization`, `ConfigurationSpaceCrystallization`, `MultiscaleVariationalRG`, `FoundationalIdentifiability`, `ConfigurationLawSelection` and `ObserverReflectionPositivity` | The listed crystallization, multiscale, prior, law and RP modules have no transitive import of the six adaptation-family modules. They use the pinned Lean/mathlib library. Original authorship does not imply mathematical novelty. |

The six Lean modules live directly under `TongWorld/`. `TongWorld/ThirdParty/` holds their provenance, notices and licenses. Among the original modules, `ErgodicCalibration`, `DimensionalSelection`, `UnboundedTransfer`, `UnboundedDynamics` and `UnboundedContinuation` transitively use at least one adaptation. The compiled baseline audits 181 modules, 1,464 public theorems, 4,007 kernel theorem declarations, and 5,078 safe declarations with zero `sorry` and zero custom axioms. Upstream proof claims and numerical output are outside the Lean trust base. [Third-party provenance](../TongWorld/ThirdParty/README.md) · [Build status](BUILD_STATUS.md)

## Canonical manuscripts and audits

[Paper I](../paper/OrderSelection.pdf) ·
[Paper II](../paper/ConfigurationStatisticalMechanics.pdf) ·
[Monograph](../paper/TongWorld.pdf) ·
[Release archive](../paper/archive/) ·
[Insight ledger](INSIGHT_LEDGER.md) ·
[Migration map](MANUSCRIPT_MIGRATION.md) ·
[Topological selection audit](TOPOLOGICAL_SELECTION_AUDIT.md)
