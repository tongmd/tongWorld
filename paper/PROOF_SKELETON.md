# Mathematical dependency and coverage ledger

This 62-item claim ledger covers the focused paper and monograph and refers to the exact public declarations
in `../docs/theorem-inventory.json`. A proved implication does not verify its
physical hypotheses. `FORMAL` means a Lean theorem covers the specified scope;
`DERIVED` means a manuscript calculation; `IMPORTED` means a named mathematical
input; `OPEN` means an explanatory or physical obligation.

## Objects, quantifiers, and limits

- `W` is a world description, `θ` a candidate observer representation. Finite
  selection results quantify over fixed finite supports. `N : ℕ` is constraint
  count, not physical time. Priors and score gaps are fixed as `N → ∞` unless a
  separate finite-size theorem explicitly bounds their dependence.
- `μ` is a normalized world prior; `ν(θ|W)` a conditional representation prior;
  `k ≥ 0` includes compatibility and cost. `Z_O(W) = Σθ k(W,θ)` and positive
  `Z = Eμ Z_O` define an actual joint law. Covariance has its probability meaning
  only when `μ` is normalized.
- `β, E_i, s_i` are real resource parameters/scores. Finite Gibbs laws require
  positive reference weights on their admissible support. Candidate probabilities
  may vanish. Entropies use nats except explicitly labeled binary bits.
- `M : A × I → ℝ` is a calibrated response matrix. A nonzero pivot and vanishing
  minors yield a scalar factorization; positivity and interval additivity are
  separate hypotheses. No rank identity supplies causal semantics.
- Causal lattice depth `N ≥ |J|` uses natural `N` and integer `J`. Its inclusive
  interval count includes endpoints. Relative continuum errors require `N > 0`
  and a fixed interior cone parameter `0 ≤ ρ < 1`.
- Reflection forms use complex observables, a nonnegative mixture, and actual
  normalization. Probabilistic likelihoods must be nonnegative on configurations.
- Finite paths have future-causal segments. Normed-space inequalities specialize
  to Minkowski geometry when the spatial norm comes from a Euclidean metric.
- Infinite-volume, coarse-graining, and continuum limits are separate. The
  universality conjecture uses `lim_k lim_N` in that order. No proof interchanges
  these limits. Heat expansions apply at small proper-time parameter, not
  uniformly over its entire integration domain.

## Dependency graph

```mermaid
flowchart TD
  P[Specified prior, compatibility and resource cost] --> J[Finite joint ensemble]
  J --> V[KL identity and unique Gibbs minimizer]
  J --> C[World marginal and covariance selection criterion]
  J --> S[Finite gap bounds and sublinear-score concentration]
  V --> F[Fluctuation response, entropy response and tails]
  OT[All tournaments and independent local tasks] --> OR[Actual intervention feasibility]
  OB[Fresh finite budgets with zero-budget mass] --> OR
  OR --> OG[Derived cyclic failure probability]
  OG --> OP[Posterior concentration with complete world counts]
  OR --> SG[Simple-cycle witnesses for sparse graphs]
  OR --> DG[Independent cylinders on disjoint triangles]
  SG --> OP
  DG --> FS[Finite samples with prior odds]
  OG --> NO[Binomial tilting under a failure tolerance]
  SG --> NO
  NO --> OP
  OP --> OO[Constructed common dependency rank]
  OO -.-> H
  D[Specified finite decision task] --> B[Bayes-optimal policy and record refinement]
  B --> S
  H[Hypothesis: selected worlds have additive causal responses] -.-> M[Shared-clock reconstruction]
  C -.-> H
  M --> A[Affine stationary clocks and calibration]
  L[Specified local dependency graph] --> G[Reachability and exact diamond count]
  G --> I[Interior continuum approximation]
  I -.-> O[Continuum order and invariant volume]
  O --> R[Conditional Lorentz reconstruction]
  Q[Specified positive sesquilinear form] --> HQ[Hilbert quotient and completion]
  J -.-> Q
  HQ -.-> TR[Specified injective positive contraction]
  TR --> T[Spectral logarithm and dynamics]
  T -.-> U[Operational quantum interpretation]
  K[Specified Gaussian geometry model] --> E[Regularized induced curvature action]
  HC[Imported manifold heat-trace expansion] --> E
  E -.-> GR[Dominant gravitational effective action]
```

Solid arrows are deductions within their declared hypotheses. Dashed arrows are
physical selection, interpretation, or continuum obligations. In particular,
clock reconstruction does not feed back as a proof of its own selection advantage.

## Load-bearing claim inventory

| ID | Application in manuscript | Mathematical obligation and dependencies | Status and exact coverage |
|---|---|---|---|
| P01 | §2 observational quotient | Equal deterministic encoding implies identical predictions; any coarse decision can be reproduced from a fine record. | FORMAL: `Selection.observational_refinement`, `decision_refinement` (module prefixes here denote files, not namespaces). |
| P02 | §2 entropy minimality | For a deterministic finite quotient Z=g(R), H(R)=H(Z)+H(R\|Z) ≥ H(Z). | FORMAL: `EntropyStructure.observation_entropy_chain_rule` and `discrete_observation_entropy` for arbitrary summable discrete laws of finite entropy, including zero atoms. |
| P03 | §3 effective-type concentration | Fixed finite support, unique maximum score, positive priors, typewise r_i(N)/N→0 imply actual normalized concentration. | FORMAL: `StatisticalStructure.extensive_score_concentration`; covers arbitrary sublinear remainders. |
| P04 | §4 finite compatibility task | An optimal deterministic decision exists; randomization cannot improve a linear success expectation; refinement cannot lower optimal success. | FORMAL: `DecisionStructure`; actual joint-mass success and forgetting-map marginalization. |
| P05 | §4 observer/world bridge | Sum over all representations; change of each world observable equals covariance divided by evidence. | FORMAL: finite joint ensemble in `ObserverSelection`; `ContinuousSelection.continuous_observer_probability_update` constructs an actual normalized posterior and proves the centered covariance identity with integrability. |
| P06 | §4 class selection | Class frequency increases iff conditional mean observer weight exceeds that of its complement, 0<p<1 and positive evidence. | FORMAL: exact two-class gain and iff. |
| P07 | §4 finite amplification | Gap Δ, prior-ratio bound A, log remainders bounded by B imply deficit ≤(k−1)Ae^(2B−NΔ). | FORMAL: actual exponential weights, not a postulated posterior-ratio bound. |
| P08 | App. observer selection | Library multiplicity, normalized-prior bounds, and score perturbation stability. | FORMAL: exponential bounds in `ObserverSelection`; actual logarithmic and normalized-prior partition bounds in `SelectionLogBounds`. |
| P09 | §4 variational functional | KL ≥0, equality iff identical probabilities; Gibbs distribution uniquely minimizes on full finite simplex. | FORMAL: `Variational`, `StatisticalStructure`; strict positive reference support, zero candidate masses allowed. |
| P10 | §4 resource sensitivity | d logZ/dβ=−mean; mean derivative=−variance; logZ convex; Chernoff bound. | FORMAL: actual finite Gibbs family, including global monotonicity. |
| P11 | App. statistical structure | Entropy derivative −βVar(E). | FORMAL for counting-measure/uniform reference only; general prior contributes an additional expected log-prior term. |
| P12 | §6 logical depth | Every finite acyclic graph has attained, feasible, pointwise-minimal longest-path labels. | FORMAL: `ClockStructure.finite_dag_longest_paths`, not just optimality conditional on a supplied depth. |
| P13 | §6 repeated calibration | Multiplicative positive response has additive log; equal factors calibrate count exactly. | FORMAL: full probability-space real L¹ ergodic Birkhoff proof in `BirkhoffErgodic`; actual product/log clock limits in `ErgodicCalibration`; independent log-rate mean, variance and RMS in `ClockFluctuations`. |
| P14 | §6 shared scale | All minors vanish + nonzero pivot iff a nonzero rank-one factorization; uniqueness up to common scale. | FORMAL constructive direction, necessary minors, uniqueness, positivity and partial-composition additivity. |
| P15 | §6 rank threshold | Select all spectral weights above η, exclude below η, ties arbitrary. | FORMAL: `RankApproximation` proves the lower bound over every actual linear map, constructs an attaining spectral truncation, identifies every non-tied optimizer rank, includes zero-penalty uniqueness, and bridges the objective to actual matrix Frobenius error and rank. No assumed Eckart–Young residual premise. |
| P16 | §6 homogeneous clock | Continuous stationary increments force affine map; increasing map has positive slope. | FORMAL: all-real continuous affine clock; `AnalyticClocks.continuous_multiplicative_clock_logarithmic` derives the logarithm directly on (0,1], with positive scale under the stated monotonicity/nontriviality assumptions. |
| P17 | §6 clock precision | Actual independent finite detector law has stated expectation, variance, fractional RMS, and Chebyshev probability bound. | FORMAL `FiniteClock` namespace, including q=1 and n=0 for nonfractional claims. |
| P18 | §6 arrow | Invariant costs/prior/likelihood preserve reversal weights. | FORMAL: reversal weight identity; actual reversible Boolean copy, joint entropy and mutual-information change, and exact n-bit uniform record-match probability in `RecordInformation`. Selection of a universal arrow remains OPEN. |
| P19 | §7 dependency cone | Local steps iff N≥|J|, product order in null coordinates. | FORMAL exact two-way reachability. Signaling capacity of a chosen update rule remains a separate hypothesis. |
| P20 | §7 volume | Inclusive causal diamond has floor((N²−J²)/2)+N+1 elements and exact parity correction. | FORMAL: actual finite interval cardinality, interior error, and actual near-null relative-error limit in `LatticeAsymptotics`; no uniform light-cone convergence asserted. |
| P21 | §7 Lorentz transformations | Continuum order automorphism preserves null families; separated volume-preserving maps have reciprocal positive affine scales. | FORMAL: `CausalOrder` classifies every product-order automorphism of the real null plane and derives reciprocal affine scales from actual Lebesgue measure preservation, without assuming separated form or differentiability. |
| P22 | §7 higher dimensions | Diamond volume v_d s^D/(D2^(D−1)); Poisson mean and variance; Maxwell plane-mode dispersion. | FORMAL: actual rest-frame product-Lebesgue diamond volume and four-dimensional coefficient in `DiamondMeasure`; actual Poisson law moments/integrability in `PoissonGeometry`; Maxwell action, first variation, and pointwise interior stationarity implication in `MaxwellEquations`/`FieldStationarity`. `PlaneWaveDispersion` derives the Lorenz gauge from transverse polarization and proves that a nonzero plane mode solves Maxwell's equations iff its wavevector is null, giving ω²=c²Σk² in Minkowski coordinates. `LorentzBoost`/`GeneralDiamond` prove the actual determinant-one rest-frame transformation, Haar measure preservation, and arbitrary future-causal endpoint formula, including null and coincident endpoints. |
| P23 | §7 shared speed toy model | Symmetric graph consensus conserves total, dissipates squared norm; connected spectral gap gives decay. | FORMAL: actual ODE conservation/dissipation plus constructed positive gap from connectedness and compactness, exponential variance decay, and coordinate convergence to the mean in `ConsensusDecay`. |
| P24 | §8 clock comparison | Positive graph ratios are potentials iff all closed-walk products are one. | FORMAL actual connected graph walks, including reverse-edge consistency. |
| P25 | §8 proper time | Sum of finite future-causal segment durations ≤ duration of summed displacement. | FORMAL: finite causal polygons; actual continuous integral inequality and flat C¹ path maximality in `ContinuousGeometry`; actual variable-metric proper-time derivative and geodesic stationarity in `CurvedGeodesics` under local timelike-strip regularity and fixed endpoints. |
| P26 | §8 Jacobi construction | Positive-lapse minimization and reparameterization of a unit-speed Jacobi geodesic into a fixed-energy mechanical trajectory. | FORMAL: global scalar inequality, equality and optimizer; a=0 is an unattained infimum over positive lapse. `JacobiDynamics` proves the integrated minimum, constructs an actual local inverse clock, differentiates the same reparameterized path twice, and derives its Newton equation and fixed energy on a positive-energy-gap region V<E. |
| P27 | §9 graph Gaussian | For α>0 and β≥0, αI+βL and its inverse are positive definite; constants are the connected graph zero mode. | FORMAL: finite graph precision; continuous Euclidean Gaussian integral, determinant normalizer, all source tilts, derived moments/integrability and covariance A⁻¹. `GaussianMoments.matrix_gaussian_maximum_entropy` proves the differential-entropy maximum among normalized densities with the same expected quadratic energy and stated integrability, with equality exactly up to almost-everywhere equality. The continuous Gibbs argument is in `ContinuousEntropy`. |
| P28 | §9 resolvent/saddle | Positive scalar exponential integral equals inverse eigenvalue; heat integrand has unique global positive saddle. | FORMAL: scalar and every actual matrix-exponential entry improper resolvent; actual scalar-killing matrix-exponential factorization and killed-graph resolvent; actual saddle-distance and full minimum-cost limits in `HeatSaddleAsymptotics`; convergent Bessel/heat integral identity and explicit two-sided bounds; `GreenFunction` proves the physical normalized kernel linear-plus-log asymptotic with a radius-independent remainder bound. `ContinuumResolvent` proves the actual kernel Fourier multiplier and both convolution inverse identities for μ−DΔ on Schwartz sources, using derived spacetime integrability and actual second Fréchet derivatives. |
| P29 | §9 reflection positivity | Actual complex boundary-mixture kernel is reflection positive; normalized nonnegative real factored conditioning preserves it. | FORMAL, with exact valid opposite-sign conditioning counterexample. |
| P30 | §9 transfer operator | Positive-form Hilbert construction, spectral logarithm and dynamics of a specified positive injective contraction, and continuous free scalar modes. | FORMAL: arbitrary positive sesquilinear-form quotient/completion; bounded functional calculus; proved bounded self-adjoint spectral multiplication representation; maximal unbounded real-multiplier domain/self-adjointness; injective positive-contraction spectral logarithm without spectral gap. `UnboundedDynamics` constructs the original-space maximal generator and proves exact transfer recovery, its heat and unitary groups, domain invariance and the strong Schrödinger derivative. For a nontrivial nonnegative generator, complex norm rigidity holds for every actual everywhere-defined exponential realization. The continuous free-mode reflection form, Fourier transform and inversion are proved. `ScalarDispersion` proves the actual massive plane-mode PDE equivalence and the energy/momentum dictionary giving E²=c²Σp²+m²c⁴. Full Osterwalder–Schrader quantum-field reconstruction is IMPORTED with its stated Euclidean axioms. |
| P31 | §9 relational/thermal time | Conditional Page–Wootters derivative; finite Gibbs modular generator; Tolman relation. | FORMAL: actual finite exponential clock and stationary matrix relation; bounded arbitrary-Hilbert contraction; `UnboundedClockDynamics` constructs the actual spectral clock on its maximal invariant domain and derives the conditional Schrödinger equation for arbitrary nonzero Planck scale; no clock ODE is assumed. Actual Gibbs trace normalization, logarithm and modular-flow phase; non-scalar temperature identifiability gives Tolman scaling from equal Gibbs states and a specified static energy redshift. General von Neumann modular theory is IMPORTED. |
| P32 | §9 Fisher/WKB | Functional variation gives continuity and quantum Hamilton–Jacobi; local Madelung substitution; WKB mass shell. | FORMAL: arbitrary-dimensional actual Fisher first variation, actual Schrödinger–Madelung equivalence and current identity, Maxwell/Klein–Gordon first variations and interior stationarity consequences, exact WKB remainder/semiclassical limit. Actual relativistic-energy rationalization, global sixth-order remainder, and IsBigO limit in `NonrelativisticEnergy`. `TwoFieldAction`/`TwoFieldSchrodinger` derive both first variations of the actual spacetime amplitude/phase action, the pointwise Euler–Lagrange equations and their actual complex wave PDE. The density/amplitude action equality is proved on a nonzero patch; stationarity is in amplitude coordinates. `KleinGordonRestPhase` proves the exact rest-phase operator identity. `EikonalRays` composes the local WKB limit with the actual constant-metric phase-gradient characteristic equation to derive zero acceleration, proper-time speed, and the actual free-particle action integral. |
| P33 | §10 predictive quantum encoding | Actual equal-mixture density spectrum and entropy <1 bit for interior p; additive independent-copy entropy; exact retrieval dimension bounds. The classical predictive comparator has one bit only for stationary p≠1/2. | FORMAL: constructed Gram-preserving isometry/ambient unitary including coincident signals, and every actual finite-word probability; arbitrary finite-dimensional, finite-outcome PSD POVM overlap bound; actual CFC von Neumann entropy of two pure states and global entropy optimality among the declared equal-prior pure-state class. `TensorEntropy`/`TensorPowers` prove entropy additivity for actual finite density matrices and arbitrary finite tensor powers, including zero eigenvalues. Exact retrieval of every n-bit word forces classical memory cardinality and pure/mixed quantum memory dimension at least 2^n. `MixedMemoryEntropy` derives orthogonal supports of the original mixed encodings and proves that their uniform average has von Neumann entropy at least n bits. |
| P34 | §10 information causality | Binary entropy quadratic bound including endpoints ⇒ entropy-budget power bound ⇒ CHSH²≤8 in the specified isotropic family; explicit classical and quantum attainment. | FORMAL `InformationBounds`; `RandomAccessProtocol`/`RandomAccessSampling` construct the recursive Boolean encoder/decoder and all-node normalized product-noise sample space. `BinaryChannelEntropy` proves the actual all-node decoder joint law, fair-input channel entropy and mutual information, then the isotropic-family CHSH bound. Independence, fair input bits and information causality are explicit operational premises. `CHSHRealization` constructs eight equally weighted local strategies attaining success 3/4 and an actual normalized Bell state with projective effects whose full tensor Born law attains success (1+1/√2)/2 and CHSH=2√2. |
| P35 | §10 qubit/event cone | Hermitian determinant and cone relation, congruence invariance, homogeneous invariant duration. | FORMAL: exact complex Hermitian cone; constructed special-linear normalization; invariant homogeneous duration; full PSD reverse triangle including singular matrices; actual congruence action kernel ±I and diagonal Lorentz boost. The full image/topological double-cover classification is a separate IMPORTED group theorem; event-cone interpretation OPEN. |
| P36 | §10 dimension argument | Gauss-law orbit stationary curvature and transient lattice walks imply integer d=3. | FORMAL: actual nearest-neighbor finite-word return law, two-sided even-time n^(-d/2) kernel bounds, finite expected visits iff d≥3, actual radial derivatives and strict stability, and their conditional d=3 implication in `DimensionalSelection`. Necessity for observerhood OPEN. |
| P37 | §11 effective gravity | Gaussian integration gives determinant; heat coefficient gives curvature term; effective-action variation gives Einstein equation. | FORMAL: actual Gaussian determinant/moments, quantified regulated heat expansion and remainder, matrix determinant/inverse/volume derivatives, connection Ricci derivative, covariant Palatini identity, and actual Levi–Civita metric compatibility/variation. `EinsteinHilbertVariation`/`EinsteinHilbertTests`/`EinsteinMatter` prove actual nonlinear metric-family composition, derived compact domination, contracted boundary cancellation, admissible curves for every compact symmetric test, Ricci symmetry, the tensor fundamental lemma, and pointwise Einstein+Λ stationarity, including the stated matter-action stress convention and 8πG/c⁴. Scope is a coordinate-box interior with globally C³ nondegenerate component extensions. The manifold heat-trace coefficient is an explicit IMPORTED analytic theorem; dominance/continuum selection/constants OPEN. |
| P38 | §12 identifiability | Any finite target law is realized by normalized inverse-weight prior when effective weights are positive. | FORMAL: finite normalized inverse-weight prior and exact posterior; continuous realization iff the inverse-weight target is integrable in `ContinuousSelection`, with positivity and normalization proved. |
| P39 | §12 countermodels | Arbitrary observer computation, machine dependence, nonlinear dispersion defeat uniqueness from bare observer premises. | FORMAL: actual partially recursive tagged prefix interpreter, prefix-free domain, one-bit distinguished code, preservation of bounded-overhead computable compilers; arbitrary finite rational law to actual uniform finite sampling table; actual lattice Bloch eigenfunction and low-momentum limit. `BooleanCircuits` constructs a finite gate circuit computing every finite Boolean truth table. Universal reversible cellular-automaton construction is IMPORTED. |
| P40 | §13 universality | Observer-compatible resource-efficient worlds concentrate on physical temporal/Lorentz/quantum/gravitational structure across ensembles. | OPEN. No global axiom or Lean theorem asserts this. |
| P41 | §5 common order | Uniform tournament ensemble, independent local parent/sign draws and fresh independent finite budgets with q(0)>0 imply ordered success1, cyclic success≤1−q(0)/(8n³), complete-world posterior bound and concentration, and one common rank for all supported tasks. | FORMAL: `InterventionRepair` defines actual satisfiability and minimizes over all clamp sets/values/states. `FiniteProductLaw` and `FiniteResourceBudget` normalize the task/budget laws. `TemporalSelectionModel` derives the failure event. `TemporalSelectionExperiments` computes the actual iid joint event, positive likelihood, and controls. `SelfParentProbability` sums the entire self-parent event to prove the stronger n^(−n) lower bound. `TournamentOrder`, `TournamentCounting`, and `TournamentPairEncoding` construct the rank and exact counts n! and 2^(n choose 2). `TemporalSelectionMain` instantiates the exact count bound and limit. No score gap, acyclicity, common rank, or transitivity is a premise of the selection theorem. |
| P42 | §5 resource robustness | Arbitrary positive intervention prices, independent normalized local draw laws bounded below by ρ>0, and a fresh independent nonnegative finite budget law with zero atom q₀>0 give cyclic success≤1−q₀ρ³ and the same posterior concentration. | FORMAL: `WeightedInterventionRepair` uses actual sum prices and existential feasible states. `TemporalSelectionRobustness` proves joint normalization, iid likelihood, derived separation, full-prior bounds, and limit. Price positivity and the full support/independence restrictions are explicit. Solver runtime and program length are uncharged. |
| P43 | §12 memory obstruction | With an unrestricted decoder and queries that distinguish worlds, exact retrieval on S is possible iff card(S)≤number of memory states. Every capacity-saturating subset is some code's exact success set. | FORMAL `CompressionObstruction`: actual encoder/decoder construction and cardinality bound. Memory capacity alone does not identify the semantic class; this does not constrain separately charged decoder complexity or acquisition costs. |
| P44 | §5 budget controls | Full control budgets and all-copy local rules remove selection. Sampling a zero/full budget once instead of independently per task changes the likelihood to (1−q₀)+q₀a(G)^N and can leave cyclic worlds with positive limiting posterior. | FORMAL core controls in `TemporalSelectionExperiments`; shared-budget likelihood and limit in `SharedBudgetControl`. The manuscript's complete shared-budget class-posterior calculation explicitly uses finite distributivity and normalization. |
| P45 | Monograph §5, focused §3 | Sparse irreflexive digraphs have success one on DAGs and failure at least q₀/(2n)^L for a simple directed cycle of length L. Every finite non-DAG has such a cycle, with 2≤L≤n. Positive DAG prior mass and q₀>0 give concentration at fixed n. | FORMAL: `GeneralGraphSelection` extracts a loop from a simple path, builds the single-flip cylinder, and applies the finite prior bound to the actual operational score. |
| P46 | Monograph §5, focused §3 | For m pairwise vertex-disjoint directed triangles, unmodified simultaneous solvability is at most (1−a)^m, a=1/(8n³), and operational failure is at least q₀[1−(1−a)^m]. | FORMAL: `DisjointTriangleSelection` proves complement-product mass for disjoint cylinders, and connects each witness to both partial solvability and the actual intervention budget event. |
| P47 | Monograph §5, focused §3 | Finite deficit retains prior odds and is bounded by termwise exponential envelopes. The graded exponent grows strictly with disjoint packing size. At fixed q₀ and tolerance, the uniform tournament sample threshold is O(n⁵). | FORMAL: `OrderSelectionScaling` proves the heterogeneous posterior inequality, explicit natural ceilings for both the graded and uniform regimes, and strict decrease of the envelopes. The additional O(n⁵/m) simplification follows by the manuscript's elementary lower bound on the graded gap. |
| P48 | Monograph §5, focused §3 | Accepting at most ηN failures gives a binomial likelihood. For 0≤η<δ, competing likelihoods are at most exp[−N(δ−η)²/(4δ)] and the posterior concentrates on the perfect class. | FORMAL: `NoisyOrderSelection` pushes forward the actual independent task-budget law, derives the binomial mass formula, proves exponential tilting and the explicit exponent, and specializes the limit to DAGs. Interior optimized KL expression is DERIVED in the focused paper. |
| P49 | Monograph §12, focused §5 and appendix | Rational cycle enumeration gives exact tournament likelihoods through n=5. Task simulations check representative rates through n=6. Sparse curves reweight empirical graph priors under exact, noisy, and control protocols. | DERIVED: odd active cycle count gives the repair cost and disjoint-family inclusion–exclusion. Computational evidence is in `experiments/order_selection_results.json` and reproduced with `scripts/run_order_selection_experiments.py`. |
| P50 | Monograph §5, focused §6 | A finite DAG has exactly one fixed point for any admissible autonomous Boolean rule. Disjoint cycles support independent bits. | FORMAL in `DAGUniqueFixedPoint`. |
| P51 | Monograph §5, focused §6 | SCC reachability is a canonical partial order. Loopless DAGs are precisely graphs with singleton SCCs. | FORMAL in `SCCCondensation`. |
| P52 | Monograph §5, focused §6 | A feedback vertex set bounds each repair. Perfect consistency holds exactly when no packing exceeds the floor. The memory-coupled posterior has strict and noisy concentration and an exact full-budget formula. | FORMAL in `HierarchicalPatternSelection`. |
| P53 | Monograph §5, focused §6 | The ordered triple-block family has size (3k)! (4/3)^k, and its cyclic subset excludes the (3k)! ordered tournaments. | FORMAL quotient-code cardinality in `HierarchicalPatternSelection`. The recovery of block boundaries from graph SCCs and the cyclic subtraction are DERIVED. |
| P54 | Monograph §12, focused §6 | The six-vertex census resolves FVS-one, packing-one, and excess-cycle posteriors and compares SCC depth across regimes. | DERIVED by exact cycle and SCC enumeration in `scripts/run_hierarchical_selection_experiments.py`. |
| P55 | Monograph §5, focused §7 | Restriction to a feedback set embeds the fixed state set into the Boolean states on that set. A rule with capacity for m bits requires at least m feedback vertices. Disjoint cycles attain independent capacity. | FORMAL in `TournamentRigidity.fixedPoint_card_le_pow_fvs`, `multibit_memory_requires_fvs`, and `cyclePacking_implies_multibit_memory`. |
| P56 | Monograph §5, focused §7 | A feedback lower bound of m forces at least m triangles. Equality forces disjoint triples. In that case the SCCs are triples or singletons, and their total order has depth n−2m. | FORMAL in `TournamentRigidity.min_triangles_rigidity`, `scc_size_ge_four_has_overlapping_triangles`, `modularTournament_scc_depth`, and `tournament_condensation_trichotomy`. The labelled count is DERIVED by ordering the SCCs and dividing by the three rotations in each triple. |
| P57 | Monograph §5, focused §7 | Reversing the edge from zero to the last vertex in a transitive orientation gives a single SCC with FVS one and success one at a positive budget floor. | FORMAL in `TournamentRigidity.giant_scc_counterexample_at_budget_one` and `giantTournament_perfect_at_positive_floor`. |
| P58 | Monograph §5, focused §7 | The odd triangle has mass 1/(2n³). Overlapping events are disjoint and vertex-disjoint events independent. Modular repair is the number of odd active triangles. The union bound with the pair correction gives the strict excess-triangle gap. | FORMAL in `ModularHierarchySelection.triangleOddEvent_mass`, `overlapping_triangleOddEvents_disjoint`, `disjoint_triangleOddEvents_indep`, `modularTournament_repair_eq_odd_count`, `bonferroni_two_lower_bound`, and both excess-triangle regime bounds. |
| P59 | Monograph §5, focused §7 | The memory phase boundary compares the DAG score 1−λ with the modular score. Coexistence keeps the prior ratio. Strict posterior deficit is geometric, and noisy posterior concentration holds below the losing failure probabilities. | FORMAL in `ModularHierarchySelection.zero_budget_memory_phase_transition`, both multimodule phase theorems, and `SelectedPhase`. Mixed budgets use the exact sum over independent module activations. |
| P60 | Monograph §5, focused §7 | Decreasing graded weights crossing 1/(2n³) strictly select the associated number of modules. Linear and power-law schedules make both the module count and SCC depth diverge. | FORMAL in `ModularHierarchySelection.graded_memory_phase_selection`, `powerModuleCount_cutoff`, and `scaling_modules_and_depth`. The leading growth orders and adjacent ties are DERIVED from the score difference and cutoff. |
| P61 | Monograph §5, focused §7 | A new modular tournament on coarse blocks at each scale groups them into SCC triples. A hierarchy on 3ᴸ vertices has L scales. | FORMAL in `ModularHierarchySelection.NestedBlockHierarchy` and `multiscale_nested_hierarchy_depth`. Each coarse map identifies precisely the SCC classes. The inherited condensation is acyclic. |
| P62 | Monograph §12, focused §7 | The exact six-vertex census checks all modular counts and likelihoods. The graded-memory posteriors use exact Boolean fixed-state capacity up to two bits. | DERIVED by `scripts/run_modular_hierarchy_experiments.py`. Every original census bin is compared with the existing JSON, and the concentration threshold is checked with integers. |

## Boundary and counterexample obligations

The verified/reviewed boundaries include zero candidate Gibbs probabilities,
constant energies, tied spectral weights, zero response matrix versus nonzero
pivot, empty detector repetitions, perfect detectors, null lattice intervals,
fixed-distance-to-null sequences, singular positive matrices, zero kinetic
tangent, zero evidence (excluded), p=1/2 predictive-state merging, and nonzero
WKB amplitude. Two algebraic counterexamples are part of the formal library:
representation preference without world selection, and reflection positivity
destroyed by valid arbitrary conditioning.

P41 and P42 discharge common-order selection in their specified finite operational ensembles. They do not discharge P40 for physical time or a continuum universality class. The claim that a model assumption holds in
our universe cannot be obtained by adding it as an unproved Lean axiom.


## Finite selection assumptions

- The vertex count n is fixed while N tends to infinity. N counts independent task contexts, not physical time steps. The world prior and task/resource laws stay fixed.
- The candidate world class includes every pair orientation. Local direction and pairwise comparability are modeling assumptions, while transitivity is derived under selection.
- A task independently samples a candidate parent and sign at each vertex. The budget is independent of the local draws and freshly sampled in every independent context.
- Success is existential constraint satisfiability after permitted equation replacements. Multiple successful repairs or assignments are counted as one successful task event.
- Repair cost counts replaced equations, or sums specified positive prices. Memory, acquisition cost, and computation time to find a satisfying state are not included.
- Ordered worlds are always feasible. Every cyclic tournament contains a triangle whose fixed local draws force odd Boolean parity. Positive cost and a zero budget then rule out every repair.
- Uniform conditioning retains the full n! versus 2^(n choose 2) world multiplicity. Any fixed prior with positive ordered mass also concentrates. Zero initial ordered mass cannot be repaired by conditioning.
- The theorem constructs a common logical order within each selected world. It does not force all worlds to share one label order, a metric time scale, or Lorentzian geometry.
