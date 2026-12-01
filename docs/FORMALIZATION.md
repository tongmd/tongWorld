# Formalization coverage

The expanded library has **170 public theorems in 14 modules**, up from 43. The complete pinned Lean 4.19.0 build and axiom audit pass. The [preserved axiom report](verification/axioms-expanded-20261201.txt) contains exactly the [source inventory](theorem-inventory.json), with only `propext`, `Classical.choice`, and `Quot.sound`. [Exact proof-source hashes](verification/proof-source-hashes.json) identify the checked inputs.

The [40-item manuscript claim ledger](../paper/PROOF_SKELETON.md) records formal results, paper derivations, imported theorems, and open physical hypotheses. Counts include useful intermediate public lemmas; they are not counts of novel scientific contributions.

| Module | Public theorems | Verified scope |
|---|---:|---|
| [Causal](../TongWorld/Causal.lean) | 13 | Exact two-way lattice reachability; conditional separated-map volume rigidity; Lorentz interval/speed algebra; original 1+1 proper-interval inequality. |
| [ClockStructure](../TongWorld/ClockStructure.lean) | 6 | Constructed finite-DAG optimal labels; shared-clock reconstruction and uniqueness; positive additive factors; continuous stationary increments imply affine clocks. |
| [DecisionStructure](../TongWorld/DecisionStructure.lean) | 5 | Actual finite success-event probability; attained deterministic Bayes policy; randomized decision bound; coarse marginalization and finer-record advantage. |
| [FiniteGeometry](../TongWorld/FiniteGeometry.lean) | 8 | Exact inclusive causal-diamond cardinality, parity corrections, interior relative error, and finite-path proper-duration inequality in any real normed spatial space. |
| [HermitianCone](../TongWorld/HermitianCone.lean) | 12 | Actual complex 2×2 PSD criterion including singular boundary; unique Pauli coordinates; future-cone equivalence; arbitrary complex congruence positivity and SL determinant invariance. |
| [InformationBounds](../TongWorld/InformationBounds.lean) | 5 | Endpoint-valid binary Pinsker inequality; entropy-budget to uniform-power bound to CHSH²≤8. Protocol and information causality remain premises. |
| [ObserverSelection](../TongWorld/ObserverSelection.lean) | 13 | Joint probability and world marginal; exact covariance shift and class-gain criterion; counterexample; finite concentration, representation-prior bounds, and score robustness. |
| [PhysicalConsequences](../TongWorld/PhysicalConsequences.lean) | 14 | Full finite spectral threshold/ties; graph-walk calibration; graph precision/inverse positivity; scalar improper resolvent; global lapse and heat saddle; actual-PMF detector moments/error bounds; ODE consensus conservation/dissipation. |
| [Quantum](../TongWorld/Quantum.lean) | 12 | Original finite reflection algebra, binary signal identities, information-causality power consequences and coordinate Minkowski algebra. |
| [QuantumStructure](../TongWorld/QuantumStructure.lean) | 28 | Complex reflection forms for actual mixture kernels; normalized real factored conditioning; opposite-sign counterexample; actual transfer matrices, unitary group and Born return; binary density spectrum and entropy saving. |
| [Selection](../TongWorld/Selection.lean) | 10 | Deterministic equivalence/refinement, normalized inverse-weight prior non-identifiability, exact odds, finite ratio bounds/limits, and reversal weight symmetry. |
| [StatisticalStructure](../TongWorld/StatisticalStructure.lean) | 23 | Prior-relative Gibbs identity and unique minimizer; moment/log-partition derivatives; variance response, convexity, entropy response, Chernoff bounds; full concentration from arbitrary typewise o(N) remainders. |
| [Time](../TongWorld/Time.lean) | 8 | Original path bound and conditional optimality, log calibration, stationary increments, necessary rank-one minors, two-mode threshold and conditional integer dimension consequence. |
| [Variational](../TongWorld/Variational.lean) | 13 | Finite KL nonnegativity and strict equality characterization, positive partition, Gibbs identity and unique minimum on the full probability simplex, uniform entropy bound. |

## Important deductions

- The shift of a world observable under observer conditioning is its covariance with the total observer partition, divided by evidence. Representation preference alone need not select a world class.
- Actual finite exponential weights satisfy an explicit concentration bound, and arbitrary typewise sublinear remainders still yield unique-best-type concentration.
- Resource response equals negative variance; log evidence is convex; these are derivatives of the actual normalized Gibbs family.
- Clock factorization is constructive and unique up to scale. Calibration requires closed-walk consistency. Detector accuracy comes from the actual finite product probability law.
- Inclusive lattice diamonds have an exact parity-corrected cardinality; the continuum approximation has a uniform relative bound only inside fixed timelike cones.
- Quantum coverage uses actual complex matrices and normalized probability kernels. The binary information inequality and full 2×2 Hermitian positive cone are proved, including boundary cases.

## Analytic imports and remaining scope

The expanded manuscript supplies derivations for Gaussian entropy/determinants, finite spectral resolvent assembly, continuum Green functions, Fisher/Madelung variation, Maxwell and WKB equations, orbit stability, heat-kernel curvature coefficients, and metric variation. These complete analytic chains are **not all Lean-certified**. Their mathematical inputs include Eckart–Young, Gaussian integration, spectral/ergodic theory, Bessel identities, differential geometry and Osterwalder–Schrader reconstruction. The ledger identifies the exact split; a scalar or finite theorem is never counted as its continuum generalization.

The selection of genuinely temporal representations, observer-supported Lorentzian continuum limits, operational quantum interpretation, the identification of the qubit cone with physical events, and dominance of an Einstein effective action remain physical hypotheses or open research questions. No global Lean axiom asserts them.

## Reproduction and inventory guard

`make lean` runs `scripts/theorem-inventory.py`, the full library build and `Audit.lean`. Every source module must appear in the root imports and every public theorem in the audit. Private helper dependencies are audited transitively. `scripts/theorem-inventory.py --write` regenerates the explicit audit and declaration inventory after source edits. The inventory recognizes the repository’s top-level declaration style; Lean, not the text scanner, checks proof validity.

See [build status](BUILD_STATUS.md), [proof audit](../paper/PROOF_AUDIT.md), and the [verification workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml).
