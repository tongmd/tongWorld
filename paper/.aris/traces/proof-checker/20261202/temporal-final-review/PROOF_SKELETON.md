# Independent source proof skeleton

## Types and quantified model

V is a finite nonempty type of n vertices. The paper restricts n≥3; the core code allows n≥1. A world is a Boolean encoding of an irreflexive asymmetric complete orientation. Trial V = V → (V × Bool). A local draw consists of a candidate parent and a Boolean bias. A supported parent is active; otherwise the vertex equation is constant. A clamp replaces one equation by any chosen constant. WithinBudget existentially quantifies all clamp sets, values and states. It charges equation replacement count, not search time, memory or algorithm description.

The one-task law has independent local draws and an independent budget. Repetitions draw the entire joint task-budget law independently conditional on one fixed world. The prior, n, task probabilities, prices and budget law are fixed before N→∞. No theorem asserts uniform convergence if these data vary with N.

## Dependency graph

```text
FiniteProductLaw ─┐
FiniteResourceBudget ─┤
InterventionRepair ───┼→ TemporalSelectionModel ─┬→ TemporalSelectionMain
TournamentOrder ─────┘                         ├→ TemporalSelectionExperiments → SharedBudgetControl
       └→ TournamentCounting → TournamentPairEncoding ─┘
TemporalPosterior ─────────────────────────────┤
InterventionRepair → WeightedInterventionRepair ─┬→ TemporalSelectionRobustness
TemporalSelectionModel + TemporalPosterior ──────┘
TemporalSelectionExperiments → SelfParentProbability
CompressionObstruction (independent memory-only obstruction)
```

The graph is acyclic. `TemporalSelectionMain` does not import the explicit experiment module; both use the same operationalSuccess definition, and `independent_joint_success_probability` in Experiments separately proves that this score's Nth power is the actual repeated feasibility-event probability. This is a definition-matched bridge, not an assumed score gap. A complete release must import both modules.

## Load-bearing obligations

1. **Law:** finite productMass is nonnegative and normalized when its local factors are. A cylinder fixes only designated local values and sums all other coordinates to one.
2. **Resource:** clamping all vertices proves feasible cardinalities nonempty. Nat.find supplies the attained actual minimum. WithinBudget iff minimumRepair≤budget establishes exact operational semantics.
3. **Ordered tasks:** supported parents inherit acyclicity. A well-founded recursive Boolean evaluator satisfies every original equation. Therefore minimumRepair=0 for every supported task.
4. **Cyclic tasks:** tournament incompleteness is not assumed; tournament completeness plus nontransitivity produces a directed triangle with distinct vertices. A specified local cylinder sets its three signs true and parents around the cycle. Odd XOR parity contradicts every unclamped state. Every successful clamp set must touch the triangle itself.
5. **Gap:** the three fixed local draws have mass (2n)^−3. The independent zero-budget event has mass q0. Budget-success probability on the cylinder is ≤1−q0. Summing the actual law proves p(G)≤1−q0/(8n³), not merely an assumption that good worlds have a larger score.
6. **World count:** actual pair-bit ↔ tournament inverse maps give 2^(n choose 2). Predecessor rank ↔ permutations gives n!. No target count is an axiom. Numerical vertex labels enumerate unordered pairs and do not restrict orientations.
7. **Actual iid likelihood:** JointTrial includes both task and budget. Its law and the repeated product law are normalized. Finite distributivity over the actual conjunction of WithinBudget events gives p(G)^N, including N=0.
8. **Posterior:** good selected mass=g because every good score is one; total bad selected mass R_N lies between zero and h r^N. g>0 gives positive evidence. Bayes normalization over every world yields g/(g+R_N), lower bound g/(g+h r^N), and deficit≤(h/g)r^N. Uniform counting weights μ=1 cancel the common normalizer and yield exact counts.
9. **Limit:** 0≤r<1 follows from q being a probability law and q0>0. The standard geometric limit and squeeze establish posterior→1 at fixed model/prior. No exchange of infinite world sums is used.
10. **Common rank:** transitivity makes predecessor sets strictly nested along edges. Their cardinalities are distinct and below n, hence a bijection to Fin n. Every supported task edge respects this same rank. Relabeling invariance follows by a predecessor-set bijection. This is within each world; there is no one rank shared across different selected worlds.
11. **Heterogeneous task/cost extension:** finite local probabilities bounded below by rho>0 give cylinder mass≥rho³; positive prices make every nonempty clamp set unaffordable at zero budget. Nonnegative capacities preserve cost-free ordered success. Actual joint normalization and iid feasibility-event powers feed the generic posterior theorem. The final weighted_worldPosterior_selection obtains the gap from these definitions.
12. **Shared-budget control:** one Bool draw chooses zero versus full budget, outside the task product. Summation gives (1−q0)+q0 a_G^N. Cyclic zero-budget score a_G<1, so finite-world evidence tends to g+(1−g)(1−q0), and the ordered posterior limit is <1 when 0<g,q0<1. This validates the necessity of fresh budgets for this particular conclusion.
13. **Memory obstruction:** answer separation forces exact encoders injective on success sets. Finite memory yields |S|≤m. For any admissible S, an injection into memory and an unrestricted lookup decoder achieve exact answers on S. At |S|=m the universal bound prevents additional successful worlds. Memory-state count alone cannot distinguish the semantics of saturated subsets.
14. **Finite likelihood positivity:** SelfParentProbability fixes every candidate parent to itself while leaving all signs free. The sum of each local event is 2·(2n)^−1=1/n, so the full event has mass n^−n. With no self edges its original equations are constants. Thus p(G)≥n^−n for every world, and positive-prior worlds retain positive posterior mass at every finite N. The earlier selfFalseTrial witness proves only (2n)^−n; the added theorem proves the manuscript's stronger stated bound.

## Imported mathematical foundations

Standard mathlib facts used: finite distributivity (`Fintype.prod_sum`), finite cardinality and permutation count, finite strict-order well-foundedness, well-founded recursion, natural-number minimum, finite embedding/cardinality principles, finite sums/products of nonnegative terms, elementary real order and powers, geometric convergence, continuity of arithmetic and finite sums. The geometric theorem's exact assumptions 0≤r<1 were inspected and discharged. The finite-cardinality bijection theorem requires injectivity and equal cardinality, both supplied.

All task-specific imported modules lie in the above reviewed graph. No broad-physics module, imported score separation, or physical-duration hypothesis enters the temporal result. Compiler checking and transitive kernel-axiom audits are separate verification evidence, not established by this source review itself.
