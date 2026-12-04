# Formalization coverage

The library checks the manuscript's mathematical deductions for actual probability measures, linear maps, operators, functions, and actions. The [build report](BUILD_STATUS.md) binds the complete compiler run and axiom audit to exact source hashes. The [claim ledger](../paper/PROOF_SKELETON.md) records the assumptions and scope of each application. The [declaration inventory](theorem-inventory.json) gives every public theorem's source location.

The source inventory lists **1,464 public theorems across 181 Lean 4 modules**.
The kernel audit covers **4,007 theorem declarations** and **5,078 safe
declarations**, with zero `sorry` and zero custom axioms. Paper I covers
finite operational selection. Paper II covers continuous configuration
selection. The monograph develops multiscale and conditional reconstruction.

## Mathematical chains

| Component | Checked constructions and deductions | Main source modules |
|---|---|---|
| Sparse graph selection | DAG success one, simple-cycle extraction and witness mass, and posterior concentration under arbitrary fixed priors with positive DAG mass. | [GeneralGraphSelection](../TongWorld/GeneralGraphSelection.lean) |
| Graded and joint scaling | Independent disjoint cylinders, simultaneous triangle solvability, strictly improving exponential envelopes, heterogeneous prior sums, and explicit natural-number sample thresholds. | [DisjointTriangleSelection](../TongWorld/DisjointTriangleSelection.lean), [OrderSelectionScaling](../TongWorld/OrderSelectionScaling.lean) |
| Bounded-error conditioning | Pushforward of independent task-budget samples, binomial mass formula, Chernoff bound and explicit exponent, and posterior concentration on the perfect class and on DAGs. | [NoisyOrderSelection](../TongWorld/NoisyOrderSelection.lean) |
| Observer selection | Normalized joint laws, covariance selection criterion, finite concentration with arbitrary sublinear remainders, continuous posterior and exact inverse-weight realizability. | [ObserverSelection](../TongWorld/ObserverSelection.lean), [ContinuousSelection](../TongWorld/ContinuousSelection.lean), [StatisticalStructure](../TongWorld/StatisticalStructure.lean) |
| Operational order selection | Actual all-repair satisfiability, finite joint task/budget law, derived uniform failure event, exact tournament/world counts, complete posterior concentration, and reconstructed common rank. | [TemporalSelectionModel](../TongWorld/TemporalSelectionModel.lean), [TemporalSelectionExperiments](../TongWorld/TemporalSelectionExperiments.lean), [TemporalSelectionMain](../TongWorld/TemporalSelectionMain.lean), [TournamentPairEncoding](../TongWorld/TournamentPairEncoding.lean) |
| Resource robustness and controls | Arbitrary positive clamp prices, normalized independent local laws with full support, actual weighted feasibility and posterior bounds, full-budget/zero-forcing controls, and shared-budget likelihood. | [WeightedInterventionRepair](../TongWorld/WeightedInterventionRepair.lean), [TemporalSelectionRobustness](../TongWorld/TemporalSelectionRobustness.lean), [SharedBudgetControl](../TongWorld/SharedBudgetControl.lean) |
| Memory obstruction | Exact query retrieval iff subset size fits memory, actual encoder/decoder construction, and arbitrary capacity-saturating success sets. | [CompressionObstruction](../TongWorld/CompressionObstruction.lean) |
| Entropy and approximation | Discrete observation entropy, continuous Gibbs optimality, all-linear-map rank-penalty lower bound and attaining truncation, including zero penalty and spectral ties. | [EntropyStructure](../TongWorld/EntropyStructure.lean), [ContinuousEntropy](../TongWorld/ContinuousEntropy.lean), [RankApproximation](../TongWorld/RankApproximation.lean) |
| Clocks | Finite-DAG construction, rank-one shared response, graph holonomy calibration, continuous logarithmic clocks, real L¹ ergodic Birkhoff theorem, actual clock moments and consensus convergence. | [ClockStructure](../TongWorld/ClockStructure.lean), [BirkhoffErgodic](../TongWorld/BirkhoffErgodic.lean), [ErgodicCalibration](../TongWorld/ErgodicCalibration.lean), [ConsensusDecay](../TongWorld/ConsensusDecay.lean) |
| Causal geometry | Exact lattice interval counting and near-null asymptotics, classification of real null-plane order automorphisms, reciprocal affine rigidity from actual Lebesgue preservation, Lorentz boosts and arbitrary-endpoint diamond volume. | [FiniteGeometry](../TongWorld/FiniteGeometry.lean), [CausalOrder](../TongWorld/CausalOrder.lean), [LorentzBoost](../TongWorld/LorentzBoost.lean), [GeneralDiamond](../TongWorld/GeneralDiamond.lean) |
| Paths and mechanical time | Continuous proper-time bound, variable-metric geodesic stationarity, integrated lapse minimization, actual local clock inverse, and a unit-speed Jacobi geodesic transformed into a fixed-energy Newton trajectory. | [ContinuousGeometry](../TongWorld/ContinuousGeometry.lean), [CurvedGeodesics](../TongWorld/CurvedGeodesics.lean), [JacobiDynamics](../TongWorld/JacobiDynamics.lean) |
| Gaussian and heat models | Actual Gaussian integrals, determinant normalizer, source tilt and covariance, matrix heat factorization and resolvent, actual convergent Bessel/Green integral and uniform logarithmic remainder, both continuum Green resolvent identities on Schwartz sources, minimizing-scale and cost limits. | [GaussianAnalysis](../TongWorld/GaussianAnalysis.lean), [GaussianMoments](../TongWorld/GaussianMoments.lean), [MatrixHeatFactorization](../TongWorld/MatrixHeatFactorization.lean), [GreenFunction](../TongWorld/GreenFunction.lean), [ContinuumResolvent](../TongWorld/ContinuumResolvent.lean), [HeatSaddleAsymptotics](../TongWorld/HeatSaddleAsymptotics.lean) |
| Quantum operators | Positive-form quotient/completion, bounded self-adjoint spectral multiplication, actual maximal self-adjoint unbounded multiplier, spectral logarithm of an injective positive contraction without a gap, original-space heat/unitary dynamics and strong generator derivative. | [HilbertReconstruction](../TongWorld/HilbertReconstruction.lean), [BoundedSpectralMeasure](../TongWorld/BoundedSpectralMeasure.lean), [UnboundedTransfer](../TongWorld/UnboundedTransfer.lean), [UnboundedDynamics](../TongWorld/UnboundedDynamics.lean) |
| Quantum time | Strong boundary continuation, norm rigidity for every actual whole-space complex exponential realization, free-mode reflection positivity and Fourier inversion, constructed unbounded-clock Page–Wootters equation, actual Gibbs logarithm/modular phases and Tolman scaling. | [ComplexTimeRealization](../TongWorld/ComplexTimeRealization.lean), [FreeModeInversion](../TongWorld/FreeModeInversion.lean), [UnboundedClockDynamics](../TongWorld/UnboundedClockDynamics.lean), [ThermalEquilibrium](../TongWorld/ThermalEquilibrium.lean) |
| Quantum information | Constructed predictive unitary and every finite word probability, actual finite-dimensional and finite-outcome POVM overlap bound, CFC entropy optimum for equal-prior two-pure-state encodings, actual finite density-matrix tensor-power entropy, exact classical/pure/mixed storage dimension bounds, and an n-bit entropy lower bound for the original uniform mixed encoding of n exactly retrievable fair bits. | [PredictiveSequences](../TongWorld/PredictiveSequences.lean), [PredictiveEntropy](../TongWorld/PredictiveEntropy.lean), [TensorPowers](../TongWorld/TensorPowers.lean), [MixedRetrieval](../TongWorld/MixedRetrieval.lean), [MixedMemoryEntropy](../TongWorld/MixedMemoryEntropy.lean) |
| Correlations | Recursive encoder/decoder, full all-node independent-noise probability, actual decoder joint law and mutual information, isotropic-family information-causality bound, explicit local classical model and full tensor Born law attaining the Bell-state boundary. | [RandomAccessSampling](../TongWorld/RandomAccessSampling.lean), [BinaryChannelEntropy](../TongWorld/BinaryChannelEntropy.lean), [CHSHRealization](../TongWorld/CHSHRealization.lean) |
| Field equations | Actual amplitude/phase, Maxwell and scalar action variations, boundary integration and smooth-test stationarity, constructed local polar wave equation, Maxwell/scalar mode dispersion, exact WKB and rest-phase identities, actual eikonal characteristics and free-particle action, global nonrelativistic remainder. | [TwoFieldSchrodinger](../TongWorld/TwoFieldSchrodinger.lean), [FieldStationarity](../TongWorld/FieldStationarity.lean), [PlaneWaveDispersion](../TongWorld/PlaneWaveDispersion.lean), [ScalarDispersion](../TongWorld/ScalarDispersion.lean), [EikonalRays](../TongWorld/EikonalRays.lean), [NonrelativisticEnergy](../TongWorld/NonrelativisticEnergy.lean) |
| Dimension and curvature | Actual lattice return law and two-sided bounds, recurrence/transience threshold, radial stability, conditional integer dimension, determinant/inverse derivatives, actual nonlinear Levi–Civita/Ricci variation, admissible compact tests and full Einstein–Hilbert stationarity with matter. | [DimensionalSelection](../TongWorld/DimensionalSelection.lean), [MetricFamilies](../TongWorld/MetricFamilies.lean), [EinsteinHilbertTests](../TongWorld/EinsteinHilbertTests.lean), [EinsteinMatter](../TongWorld/EinsteinMatter.lean) |
| Countermodels | Actual partially recursive tagged prefix interpreter and compiler overhead, arbitrary rational law as a finite sampling table, universal finite Boolean gate construction, actual lattice Bloch mode with quadratic dispersion. | [DescriptionMachines](../TongWorld/DescriptionMachines.lean), [BooleanCircuits](../TongWorld/BooleanCircuits.lean), [LatticeDispersion](../TongWorld/LatticeDispersion.lean) |

## Computational crystallization

[ExactCriticalWindow](../TongWorld/ExactCriticalWindow.lean) checks the score formula for cyclic triangles, Landau's cut excess, the strong-connectivity span lower bound and the exact span–triangle identity. It also checks the finite generating product and Chernoff bound (for $0\le q\le 1/2$), the exact-window trimer fugacity limit and the modular partition limit when $nz_n\to\mu$. The manuscript proves the full SCC renewal and the estimate that large SCCs have vanishing posterior weight.

[ObserverMeasureAndGroupUniversality](../TongWorld/ObserverMeasureAndGroupUniversality.lean)
checks Burnside--Jordan bounds, uniform monodromy and exact example fractions.
A disjoint active-cycle cover yields the per-trial fixed-point product. Label
averaging gives the observer moments, topology neutrality and the single-trimer
posterior regimes. The module checks the modular likelihood, the Bonferroni
excess-triangle deficit, the finite tournament posterior transition and the
rescaled modular partition limit. The manuscript extends the critical limit
to the full tournament ensemble via SCC renewal.

[UnifiedCriticalWindow](../TongWorld/UnifiedCriticalWindow.lean) checks the entropy
amplitude as an exact relative-entropy sum, the derivative at neutrality,
both forms of the critical divergence, the cyclic amplitude, the ambient
score at equal sizes, the triangle Bonferroni bound and uniqueness of the source SCC.
It proves that active SCCs stay on one side of the source cut and checks the abstract
renewal excess estimate and transfers the three Poisson limits under the
vanishing-excess hypotheses. It also checks the observer-score derivative,
strict near-neutral comparisons and the supercritical modular and triangle bounds. The tournament-specific renewal
identity, large-SCC asymptotics, and application to the full tournament
posterior remain at manuscript level.

[ComputationalCrystallization](../TongWorld/ComputationalCrystallization.lean) covers
finite-alphabet fixed-point uniqueness, feedback-set restriction, disjoint
feedback blocks, and the wiring minimum with an exact latch equality case.
It checks real-temperature Gibbs concentration on a prior with positive mass
on the minimizers, cyclic shift solvability and counting over finite abelian
groups, and the graph-independent SCC-size bound and equality condition.
The hard-trimer coefficient sum is proved to satisfy the recurrence, with
the cubic root, pressure limit, derivative and endpoint limits. The two-class
posterior identity and a ternary filtration with exact SCC sizes and zero
reciprocal pairs complete the construction. The numerical suite checks the
full tournament census, samples random Boolean rules, and evaluates a
sparse Gibbs count and independent defect law.

## Hierarchical pattern selection

- [DAGUniqueFixedPoint](../TongWorld/DAGUniqueFixedPoint.lean) constructs a unique
  fixed point by well-founded recursion, and an embedding of Boolean words
  into fixed states on disjoint feedback blocks.
- [SCCCondensation](../TongWorld/SCCCondensation.lean) proves partial and strict
  order on the quotient by mutual reachability.
- [HierarchicalPatternSelection](../TongWorld/HierarchicalPatternSelection.lean)
  proves the feedback-set upper bound, the disjoint-cycle gap, the exact
  packing criterion for perfect consistency, the three phase conclusions
  with noisy Phase II, and the full-budget posterior formula. The same
  module counts ordered block codes by a permutation quotient. The
  manuscript proves how to recover each code from its tournament.


- [TournamentRigidity](../TongWorld/TournamentRigidity.lean) bounds fixed-state
  capacity by feedback-set size, proves sharp tournament triangle rigidity,
  identifies the SCC sizes and exact depth, and constructs both modular
  tournaments and the one-clamp giant-SCC counterexample.
- [ModularHierarchySelection](../TongWorld/ModularHierarchySelection.lean)
  computes the odd-activation probability and modular repair count, proves
  the Bonferroni gap, and derives exact phase transitions at zero and mixed
  budgets. It checks geometric posterior deficits, tolerance for failed
  episodes, graded memory selection, the two scaling limits, and the
  quotients of the recursive block construction. The labelled modular count
  and the leading growth orders are derived in the papers.

- [JointLimitAndStratifiedHierarchy](../TongWorld/JointLimitAndStratifiedHierarchy.lean)
  proves the uniform finite modular deficit, the strict and graded joint
  limits along sixth-degree episode schedules, and the noisy joint limit
  along a ninth-degree schedule. It identifies the natural stratified
  quotient reachability and proves that a second cyclic tournament layer
  cannot coexist with monotone edge inclusion and a tournament base layer.
  The positive-prior product-score theorem reduces to the one-layer case.

## Scope of the conclusions

The field and metric variational results are local coordinate statements with explicit smoothness, nondegeneracy and boundary conditions. The Einstein theorem derives admissible curves for every compact symmetric test tensor, differentiates the actual action, and uses the fundamental lemma to obtain pointwise equations. A supplied matter action defines its stress tensor through its actual directional derivative. The theorem derives the manuscript's coefficient `8πG/c⁴` from that convention.

The spectral logarithm does not assume an invertible transfer operator or positive spectral gap. The generator is an actual partial linear map on its maximal domain. The evolution theorem proves domain invariance and the strong derivative. Complex norm rigidity quantifies over everywhere-defined realizations of the exponential multiplier for a nontrivial nonnegative generator. It does not assert that negative-real-time evolution exists for every unbounded generator.

The manuscript also discusses named external results, including full Osterwalder–Schrader quantum-field reconstruction, general von Neumann modular theory, the curved-manifold heat-trace coefficient, the full spinor/Lorentz covering classification, and the Hardy, Gleason and Lovelock theorems. Their complete statements and proofs are not reproduced by this library. The checked regulated heat calculation takes its expansion as an explicit analytic input. The finite/one-particle constructions do not silently stand in for these general results.

The intervention model derives order selection in an ensemble of all tournaments from its actual tasks and resource limits. It constructs a common logical rank, without charging solver runtime or claiming a metric duration. Extending that mechanism to physical clocks, a shared Lorentzian continuum, the operational interpretation of the reconstructed Hilbert space, event-cone identification, and gravitational dominance remain physical hypotheses. Lean verifies the implications from stated premises; it does not provide empirical evidence that those premises hold in our universe.

## Reproduction and audit

`make lean` checks source inventory equality, builds every source module, runs every public `#print axioms`, and independently scans the imported kernel environment, including private and generated theorems and unused proof-valued definitions. The latter audit rejects every transitive axiom except `propext`, `Classical.choice`, and `Quot.sound`. A before/after SHA-256 guard rejects changes to proof inputs during verification.

The source inventory is a coverage guard, not a replacement for Lean's kernel. Public theorem counts include intermediate lemmas and are not counts of scientific contributions. The kernel audit independently enumerates the compiled environment.

[Third-party provenance](../TongWorld/ThirdParty/README.md) records the adapted Birkhoff, spectral and lattice-walk proofs, their original source revisions, copyright notices and complete supplied licenses. These source adaptations are compiled by the same pinned Lean/mathlib toolchain as the rest of the project.

## Continuous configurations and multiscale variation

| Module | Public theorems | Checked scope |
|---|---:|---|
| [ConfigurationSpaceCrystallization](../TongWorld/ConfigurationSpaceCrystallization.lean) | 31 | Circle overlap, sign invariant and entropy, Bessel identities and exact global onset, critical exponent, finite spectral threshold, exchangeable kernel and explicit four-state Potts witness |
| [MultiscaleVariationalRG](../TongWorld/MultiscaleVariationalRG.lean) | 23 | Scalar Gaussian mode optimum, exact semigroup and continuous interpolation, power-law pruning depth, exchangeable spectrum, finite conditional Gibbs tower, additive defects, counterexamples, generator classification |

The large-deviation transfer to the tilted ensemble, Gaussian bottleneck channel reduction, and Kolmogorov–Nagumo representation are imported. The product-circle extension, general Potts coexistence equation, and spectral and thermodynamic branch calculations are manuscript results or numerical evidence, as marked in the ledger.

## Foundational law selection

| Module | Checked scope |
|---|---|
| [FoundationalIdentifiability](../TongWorld/FoundationalIdentifiability.lean) | Projectively consistent Haar-marginal countermodels, exact nematic expectations and their limits, finite posterior odds under prior perturbation, and an extensive phase flip. |
| [ConfigurationLawSelection](../TongWorld/ConfigurationLawSelection.lean) | Fourier identities and entropy extremizers, global simplex equality cases, finite pure-mode degeneracy, normalized law marginal, anti-alignment, Gaussian attenuation, scalar critical values and strict lowest-mode preference, partition derivatives and the finite-space three-regime limit under uniform convergence. |
| [ObserverReflectionPositivity](../TongWorld/ObserverReflectionPositivity.lean) | Finite tree and cycle formulas, high Fourier mode annihilation, Gram and Schur product preservation, normalized probabilistic conditioning, necessity over all RP bases, and a finite non-PSD witness. |

The following four modules add 60 public theorems.

| Module | Public theorems | Checked scope |
|---|---:|---|
| [ContinuousLawSelectionLimits](../TongWorld/ContinuousLawSelectionLimits.lean) | 12 | Continuous partition derivative and density-ratio control, uniform tilt and three-regime noise limits from exponential concentration at $b=1$, and the three growing-cutoff results. |
| [CriticalFluctuations](../TongWorld/CriticalFluctuations.lean) | 14 | Bessel and Cramér bounds and expansions, quartic exponent convergence and tails, exact radial integrals and moments, and the XY comparison. |
| [QuenchedGraphSelection](../TongWorld/QuenchedGraphSelection.lean) | 16 | Continuous tree and cycle partitions, tree path correlations and graft invariance, Bethe susceptibility and ER versus regular thresholds, and strict matched Jensen for $G(n,3)$. |
| [EndogenousGeometryAndOS](../TongWorld/EndogenousGeometryAndOS.lean) | 18 | Flat exchangeable contrasts, Witten similarity and von Mises ground state, Fourier heat-generator limit, complete finite OS quotient, time-local weighted transfer and spectral unitary group, and a cross-time semigroup counterexample. |

Paper II maps the selection declarations to sections. The monograph maps the geometry and transfer declarations. It establishes exponential concentration at $b=1$ using the analytic product-circle Laplace principle. The critical weak and moment limit uses analytic Kluyver and tilted Fourier inversion. Coifman–Lafon normalization supplies the continuum generator on $S^1$. Lean checks the operator identities after this identification, and the [numerical results](../experiments/complete_derivation_results.json) measure finite graph and spectral behavior. Sparse thermodynamic free energy, geometry without a supplied manifold, continuum OS reconstruction and induced gravity remain open.

## Phase V

| Module | Public theorems | Scope |
| --- | ---: | --- |
| [FourierFlowConservation](../TongWorld/FourierFlowConservation.lean) | 9 | Heterogeneous edge partition, orientation invariance, tree neutrality, simple-cycle agreement, parallel resonances, articulation and leaf grafts. |
| [HeterogeneousLawUnification](../TongWorld/HeterogeneousLawUnification.lean) | 13 | Exact bubble marginalization, binary threshold, Potts profile coexistence, growing-alphabet boundary, subextensive evidence and symmetry breaking. |
| [JointCriticalWindows](../TongWorld/JointCriticalWindows.lean) | 6 | Exponent and tail estimates, positive increasing quartic normalizer, posterior limit conditional on normalized partition convergence, and low-frequency preference. |
| [RelationalCycleSpace](../TongWorld/RelationalCycleSpace.lean) | 11 | Incidence rank and parity, cycle and homology cardinalities, rank blindness and erasure recovery witness. |
| [QuantumPhaseIdentifiability](../TongWorld/QuantumPhaseIdentifiability.lean) | 9 | Diagonal statistics, purity and swap witnesses, signed-loop obstruction, logical Pauli algebra, GHZ and four-qubit stabilizer compression. |
| [ObserverDynamicsConsistency](../TongWorld/ObserverDynamicsConsistency.lean) | 6 | Stationary generator non-uniqueness, positive stochastic enlarged transfer, exact semigroup and recovery of two observed cuts. |

The joint critical-window density and posterior error rate use analytic local
Fourier inversion in Paper II. The dense Potts reduction combines Lean
profile bounds with an analytic reduction of simplex maxima to the permitted
profiles. The eight-edge torus calculation and finite entropy subtraction
are numerical controls. The four-qubit local-compression witnesses and
explicit two-state record dilation are kernel checked.

## Canonical manuscripts and audits

[Paper I](../paper/OrderSelection.pdf) ·
[Paper II](../paper/ConfigurationStatisticalMechanics.pdf) ·
[Monograph](../paper/TongWorld.pdf) ·
[Release archive](../paper/archive/) ·
[Insight ledger](INSIGHT_LEDGER.md) ·
[Migration map](MANUSCRIPT_MIGRATION.md) ·
[Topological selection audit](TOPOLOGICAL_SELECTION_AUDIT.md)
