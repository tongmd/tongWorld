# Mathematical dependency and coverage ledger

This ledger refers to the expanded manuscript and the exact public declarations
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
  D[Specified finite decision task] --> B[Bayes-optimal policy and record refinement]
  B --> S
  H[Hypothesis: selected worlds have additive causal responses] -.-> M[Shared-clock reconstruction]
  C -.-> H
  M --> A[Affine stationary clocks and calibration]
  L[Specified local dependency graph] --> G[Reachability and exact diamond count]
  G --> I[Interior continuum approximation]
  I -.-> O[Continuum order and invariant volume]
  O --> R[Conditional Lorentz reconstruction]
  Q[Specified reflection-positive static kernel] --> T[Finite positive transfer and unitary models]
  J -.-> Q
  T -.-> U[Operational quantum interpretation]
  K[Specified Gaussian geometry model] --> E[Regularized induced curvature action]
  E -.-> GR[Dominant gravitational effective action]
```

Solid arrows are deductions within their declared hypotheses. Dashed arrows are
physical selection, interpretation, or continuum obligations. In particular,
clock reconstruction does not feed back as a proof of its own selection advantage.

## Load-bearing claim inventory

| ID | Application in manuscript | Mathematical obligation and dependencies | Status and exact coverage |
|---|---|---|---|
| P01 | §2 observational quotient | Equal deterministic encoding implies identical predictions; any coarse decision can be reproduced from a fine record. | FORMAL: `Selection.observational_refinement`, `decision_refinement` (module prefixes here denote files, not namespaces). |
| P02 | §2 entropy minimality | For a deterministic finite quotient Z=g(R), H(R)=H(Z)+H(R\|Z) ≥ H(Z). | DERIVED from IMPORTED entropy chain rule; arbitrary stochastic/quantum optimality is not asserted. |
| P03 | §3 effective-type concentration | Fixed finite support, unique maximum score, positive priors, typewise r_i(N)/N→0 imply actual normalized concentration. | FORMAL: `StatisticalStructure.extensive_score_concentration`; covers arbitrary sublinear remainders. |
| P04 | §4 finite compatibility task | An optimal deterministic decision exists; randomization cannot improve a linear success expectation; refinement cannot lower optimal success. | FORMAL: `DecisionStructure`; actual joint-mass success and forgetting-map marginalization. |
| P05 | §4 observer/world bridge | Sum over all representations; change of each world observable equals covariance divided by evidence. | FORMAL: `ObserverSelection`; ordinary covariance assumes normalized baseline. |
| P06 | §4 class selection | Class frequency increases iff conditional mean observer weight exceeds that of its complement, 0<p<1 and positive evidence. | FORMAL: exact two-class gain and iff. |
| P07 | §4 finite amplification | Gap Δ, prior-ratio bound A, log remainders bounded by B imply deficit ≤(k−1)Ae^(2B−NΔ). | FORMAL: actual exponential weights, not a postulated posterior-ratio bound. |
| P08 | App. observer selection | Library multiplicity, normalized-prior bounds, and score perturbation stability. | FORMAL exponential bounds; DERIVED logarithmic consequences. |
| P09 | §4 variational functional | KL ≥0, equality iff identical probabilities; Gibbs distribution uniquely minimizes on full finite simplex. | FORMAL: `Variational`, `StatisticalStructure`; strict positive reference support, zero candidate masses allowed. |
| P10 | §4 resource sensitivity | d logZ/dβ=−mean; mean derivative=−variance; logZ convex; Chernoff bound. | FORMAL: actual finite Gibbs family, including global monotonicity. |
| P11 | App. statistical structure | Entropy derivative −βVar(E). | FORMAL for counting-measure/uniform reference only; general prior contributes an additional expected log-prior term. |
| P12 | §5 logical depth | Every finite acyclic graph has attained, feasible, pointwise-minimal longest-path labels. | FORMAL: `ClockStructure.finite_dag_longest_paths`, not just optimality conditional on a supplied depth. |
| P13 | §5 repeated calibration | Multiplicative positive response has additive log; equal factors calibrate count exactly. | FORMAL exact identities. Ergodic convergence uses IMPORTED ergodic theorem with stationary ergodic integrable rates; independent variance calculation is DERIVED. |
| P14 | §5 shared scale | All minors vanish + nonzero pivot iff a nonzero rank-one factorization; uniqueness up to common scale. | FORMAL constructive direction, necessary minors, uniqueness, positivity and partial-composition additivity. |
| P15 | §5 rank threshold | Select all spectral weights above η, exclude below η, ties arbitrary. | FORMAL full finite subset objective in `PhysicalConsequences`; IMPORTED matrix Eckart–Young residual theorem connects it to Frobenius-rank approximation. |
| P16 | §5 homogeneous clock | Continuous stationary increments force affine map; increasing map has positive slope. | FORMAL for all real arguments via continuous additive maps. Log calibration uniqueness follows by substitution f(e^x). |
| P17 | §5 clock precision | Actual independent finite detector law has stated expectation, variance, fractional RMS, and Chebyshev probability bound. | FORMAL `FiniteClock` namespace, including q=1 and n=0 for nonfractional claims. |
| P18 | §5 arrow | Invariant costs/prior/likelihood preserve reversal weights. | FORMAL weight identity. Reversible-copy mutual information and random-record probability are DERIVED finite examples; selected universal arrow OPEN. |
| P19 | §6 dependency cone | Local steps iff N≥|J|, product order in null coordinates. | FORMAL exact two-way reachability. Signaling capacity of a chosen update rule remains a separate hypothesis. |
| P20 | §6 volume | Inclusive causal diamond has floor((N²−J²)/2)+N+1 elements and exact parity correction. | FORMAL actual finite set cardinality, interior error bound. Near-null relative limit is DERIVED from exact formula; no uniform light-cone limit claimed. |
| P21 | §6 Lorentz transformations | Continuum order automorphism preserves null families; separated volume-preserving maps have reciprocal positive affine scales. | FORMAL separated signed-area rigidity and interval/speed algebra; DERIVED null-family classification and smooth integration in manuscript. Finite lattice Lorentz symmetry not asserted. |
| P22 | §6 higher dimensions | Diamond volume v_d s^D/(D2^(D−1)); Poisson mean and variance; Maxwell characteristics. | DERIVED integral and field variation; IMPORTED Euclidean-ball volume and Poisson moments. Common spacetime geometry is a premise. |
| P23 | §6 shared speed toy model | Symmetric graph consensus conserves total, dissipates squared norm; connected spectral gap gives decay. | FORMAL actual ODE conservation/dissipation; IMPORTED finite symmetric spectral decomposition for exponential convergence. Not an interacting-field beta function. |
| P24 | §7 clock comparison | Positive graph ratios are potentials iff all closed-walk products are one. | FORMAL actual connected graph walks, including reverse-edge consistency. |
| P25 | §7 proper time | Sum of finite future-causal segment durations ≤ duration of summed displacement. | FORMAL arbitrary real normed spatial space; continuous paths and curved geodesic variation are DERIVED/IMPORTED with regularity assumptions. |
| P26 | §7 Jacobi construction | a/e+be has global minimum 2√ab at √(a/b) for a,b>0. | FORMAL global inequality, equality and optimizer; a=0 is an unattained infimum over positive lapse. |
| P27 | §8 graph Gaussian | αI+βL is positive definite with positive inverse; constants are the connected graph zero mode. | FORMAL finite simple graph α>0,β≥0. Gaussian determinant, covariance, and differential-entropy optimum are DERIVED using IMPORTED Gaussian integral and entropy inequality. |
| P28 | §8 resolvent/saddle | Positive scalar exponential integral equals inverse eigenvalue; heat integrand has unique global positive saddle. | FORMAL scalar improper integral and global saddle; finite matrix assembly DERIVED from spectral theorem; Bessel continuum representation and asymptotic IMPORTED from DLMF. |
| P29 | §8 reflection positivity | Actual complex boundary-mixture kernel is reflection positive; normalized nonnegative real factored conditioning preserves it. | FORMAL, with exact valid opposite-sign conditioning counterexample. |
| P30 | §8 transfer operator | Two-state positive matrix, modes, powers, stochastic semigroup, unitary group, and Born return probability. | FORMAL actual complex matrices. General self-adjoint logarithm/spectral continuation and OS Hilbert reconstruction IMPORTED under stated hypotheses. |
| P31 | §8 relational/thermal time | Conditional Page–Wootters derivative; finite Gibbs modular generator; Tolman relation. | DERIVED conditional derivatives; ideal clock spectrum/domain and equilibrium geometry assumed; general modular theory IMPORTED. |
| P32 | §8 Fisher/WKB | Functional variation gives continuity and quantum Hamilton–Jacobi; local Madelung substitution; WKB mass shell. | DERIVED complete algebra/variation in appendices, positive density/nonzero amplitude and boundary conditions explicit. Not Lean-certified differential field theory. |
| P33 | §9 predictive quantum encoding | Actual equal-mixture density spectrum and entropy <1 bit for interior p; classical comparator has one bit only for stationary p≠1/2. | FORMAL matrix/spectrum/entropy. Gram-preserving isometry extension and POVM overlap bound are DERIVED using IMPORTED finite Hilbert facts. |
| P34 | §9 information causality | Binary entropy quadratic bound including endpoints ⇒ entropy-budget power bound ⇒ CHSH²≤8. | FORMAL `InformationBounds`; independent recursive box protocol and information-causality principle are explicit premises. |
| P35 | §9 qubit/event cone | Hermitian determinant and cone relation, congruence invariance, homogeneous invariant duration. | FORMAL scalar identities plus complex-matrix results in `HermitianCone`; DERIVED invariant-function normalization and matrix reverse triangle. Identifying this with the event cone OPEN. |
| P36 | §9 dimension argument | Gauss-law orbit stationary curvature and transient lattice walks imply integer d=3. | DERIVED orbit calculation; IMPORTED walk transience; FORMAL final integer implication. Necessity for observerhood OPEN. |
| P37 | §10 effective gravity | Gaussian integration gives determinant; heat coefficient gives curvature term; effective-action variation gives Einstein equation. | DERIVED with Gaussian/heat/spectral/differential-geometric IMPORTS and explicit regularization and boundary conventions. Dominance, continuum limit, matter and constants OPEN. |
| P38 | §11 identifiability | Any finite target law is realized by normalized inverse-weight prior when effective weights are positive. | FORMAL existence, prior nonnegativity/normalization, evidence positivity and exact target posterior. |
| P39 | §11 countermodels | Arbitrary observer computation, machine dependence, nonlinear dispersion defeat uniqueness from bare observer premises. | Constructive manuscript counterarguments; IMPORTED universal computation and prefix-machine invariance. |
| P40 | §12 universality | Observer-compatible resource-efficient worlds concentrate on physical temporal/Lorentz/quantum/gravitational structure across ensembles. | OPEN. No global axiom or Lean theorem asserts this. |

## Boundary and counterexample obligations

The verified/reviewed boundaries include zero candidate Gibbs probabilities,
constant energies, tied spectral weights, zero response matrix versus nonzero
pivot, empty detector repetitions, perfect detectors, null lattice intervals,
fixed-distance-to-null sequences, singular positive matrices, zero kinetic
tangent, zero evidence (excluded), p=1/2 predictive-state merging, and nonzero
WKB amplitude. Two algebraic counterexamples are part of the formal library:
representation preference without world selection, and reflection positivity
destroyed by valid arbitrary conditioning.

No formal theorem discharges P40. The claim that a model assumption holds in
our universe cannot be obtained by adding it as an unproved Lean axiom.
