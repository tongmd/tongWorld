# Formalization coverage

All listed theorem names are in the `TongWorld` namespace. This is a proof-source inventory, **not a kernel-verification report**. Run the pinned build and inspect the audit to establish status. Assumptions appear as theorem arguments. Standard mathlib foundations may rely on classical choice, propositional extensionality and quotient soundness.

| Paper topic | Lean declarations | Exact scope |
|---|---|---|
| Operational equivalence | `observational_refinement`, `decision_refinement` | Exact deterministic decoders and policy refinement; entropy optimality not formalized. |
| Static crystallization | `static_odds`, `posterior_deficit_bound`, `two_type_concentration`, `finite_relative_mass_vanishes`, `finite_ratio_concentration` | Exact odds, finite tail bound, geometric and general finite ratio limits; deriving ratio limits from arbitrary sublinear asymptotics remains outside the code. |
| Anthropic non-identifiability | `normalize_sum`, `anthropic_nonidentifiability` | Full finite positive-effective-weight statement; an arbitrary normalized target is obtained by a normalized inverse-weight prior. |
| Arrow of time | `reversal_symmetry` | Symmetry of unnormalized weights under invariant prior, cost and likelihood. |
| Logical depth | `path_depth_bound`, `minimal_logical_depth` | Lower bound for paths and optimality when the longest path is attained; finite-DAG construction is in the paper, not Lean. |
| Common clock | `log_clock_additive`, `repeated_clock`, `stationary_increment_additive`, `shared_clock_minor`, `rank_one_threshold` | Exact calibration identities, additive increments, vanishing minors, scalar two-mode threshold; no general SVD theorem or ergodic theorem proof. |
| Local dependency lattice | `reach_bound`, `reach_complete`, `reach_iff`, `null_order` | Inductive local paths on integer displacement and natural depth, exact two-way cone characterization. |
| Lorentz geometry | `diamond_interval`, `separable_volume_rigidity`, `null_scaling_invariant`, `null_boundary_invariant`, `boost_interval`, `invariant_speed`, `invariant_speed_left` | Product order and interval algebra; signed-area rigidity for already separated maps. General order-automorphism classification and discrete count asymptotic are in the paper only. |
| Proper time | `proper_interval_superadditive`, `two_segment_action_minimal` | 1+1-dimensional reverse triangle inequality and two-segment free action. Not a proof of curved-spacetime geodesics. |
| Reflection positivity | `reflection_positive`, `conditional_product_factorization` | Finite real quadratic form under conditional product structure, not full Osterwalder–Schrader reconstruction. |
| Quantum predictive compression | `binary_signal_norm`, `binary_signal_overlap` | Normalization and overlap for the two-state model. Not a proof of von Neumann entropy advantage or general quantum optimality. |
| Information causality | `bernoulli_growth`, `base_le_one_of_uniform_bound`, `information_causality_bound`, `chsh_squared_bound` | From the uniform power bound to the squared Tsirelson bound. The entropy and recursive protocol premises are explicit. |
| Qubit cone | `hermitian_minkowski`, `hermitian_eigenvalue_cone`, `hermitian_null_congruence` | Real-coordinate determinant and eigenvalue algebra; no identification with physical spacetime. |
| Dimension selection | `three_dimensional_selection` | Conditional integer consequence of 2 < d < 4, not a proof of the physical hypotheses. |
| Light | `massless_speed` | Positive massless dispersion implies the phase-speed ratio; Maxwell dynamics not formalized. |

## Unproved physical bridges

- The measure on primordial worlds and a machine-independent resource cost.
- Why stable observers preferentially select a causal, one-dimensional temporal representation.
- Emergence of a common 3+1-dimensional Lorentzian cone from general static structures.
- Identification of quantum positive cones with local event cones; Born rule, quantum field reconstruction and gauge dynamics.
- Dynamical geometry and the induced Einstein action (including regularization, matter coupling, and measured constants).

These are deliberately not introduced as global Lean axioms. See the paper for the conditional derivations and counterexamples.
