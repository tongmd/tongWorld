# Independent mathematical and source audit

**Verdict: PASS for the declared finite temporal-selection mathematical/source scope.** The main selection mechanism is derived from the actual task equations and finite resource law. It does not assume the desired score gap, acyclicity, transitivity, or a common rank. No unresolved load-bearing mathematical gap was found in the reviewed final sources. This is a source review with independent exact checks, not a replacement for the parent workflow's compiler and kernel-axiom verification.

Reviewer: `/root/temporal_final_review`, a fresh independent agent. The actual assignment is preserved in `REVIEW_PROMPT.md`. Exact reviewed versions are copied into `inputs/` and hashed in `all-source-hashes.json`. `PROOF_SKELETON.md` records the dependency chain and quantified obligations. The reviewer did not edit repository proofs/manuscript or run builds. Broader physics modules and literature novelty are outside this verdict.

## The proved mechanism

The world class really contains every tournament: pair bits and Boolean tournament encodings are explicitly inverse. Ordered worlds are explicitly equivalent to permutations through the predecessor-count rank, so the counts are exactly 2^(n choose 2) and n!, without a cardinality axiom or a planted common ordering.

The local equation task independently draws a candidate parent and a Boolean sign at each vertex. A candidate is active only if supported by that world's orientation. The repair resource is the number of original equations replaced by constants. `minimumRepair` minimizes over actual clamp sets, values and satisfying states, with existence and attainment proved. `WithinBudget` is equivalent to comparing the minimum with the sampled resource capacity. Successful controllers or states are not counted multiple times.

An ordered world supports a well-founded recursive evaluation, hence every task succeeds without a clamp. A nontransitive tournament contains a directed triangle. Fixing the three corresponding parent/sign pairs to an odd-parity cycle has actual product-law probability 1/(8n³), with all remaining coordinates unrestricted. Its equations cannot be satisfied unless at least one triangle vertex is clamped. Independently sampling zero budget with probability q0 therefore gives actual failure mass at least q0/(8n³). This proves the gap rather than postulating it.

`TemporalSelectionExperiments` defines the sample space as task × budget, proves its mass and repeated product mass normalized, and sums the all-success event to obtain p(G)^N. Thus fresh budgets are present inside the repeated product. `TemporalSelectionMain` then uses the same operational-success definition in the complete world posterior. Good selected mass is g; the entire bad selected mass R_N is bounded by h r^N. Positive g ensures nonzero evidence, and the posterior is g/(g+R_N) ≥ g/(g+h r^N). The exact world counts give the uniform-prior formula. The geometric limit proves convergence for every fixed finite model and fixed prior with positive ordered mass.

The reconstructed predecessor count is a bijection within each ordered world and represents every edge. The same rank works for all supported tasks in that world. No one common rank across different worlds is asserted: a uniform prior retains symmetry among the n! possible ordered worlds.

## Complete source coverage

All definitions, proofs, private helpers and declarations in these fifteen Lean modules were read:

| Module | Substantive obligation checked |
| --- | --- |
| FiniteProductLaw | Product normalization, exact cylinder masses, weighted bad-event bound |
| FiniteResourceBudget | Actual budget tails, finite geometric law, normalization, exponential resource factor |
| InterventionRepair | Actual Boolean equations, minimization, attained repair, all-clamp feasibility, acyclic evaluation, odd-cycle obstruction |
| WeightedInterventionRepair | Actual summed prices, zero-budget equivalence, odd-triangle price obstruction, free-price control |
| TournamentOrder | Triangle/transitivity equivalence, acyclicity, constructed rank, full-range bijection, relabeling |
| TournamentCounting | Actual Boolean worlds and ordered-world/permutation equivalence |
| TournamentPairEncoding | Both directions of pair-bit encoding and exact full-world count |
| TemporalPosterior | Actual finite independent likelihood, complete evidence sums, ratio bounds, positive denominator and convergence |
| TemporalSelectionModel | World-independent task draws, supported equations, actual probability, derived uniform gap and order criterion |
| TemporalSelectionMain | Actual tournament ensemble, exact prior masses, operationally instantiated posterior bound and limit |
| TemporalSelectionExperiments | Explicit task-budget joint law, iid repeated law, finite success positivity and negative controls |
| TemporalSelectionRobustness | Nonuniform local product law, positive heterogeneous prices, actual weighted likelihood and derived final posterior theorem |
| SharedBudgetControl | Actual once-sampled zero/full budget mixture and nonconcentrating posterior limit |
| SelfParentProbability | Unrestricted-sign self-parent event of mass n^(-n), and corresponding actual success lower bound |
| CompressionObstruction | Arbitrary query encoders/decoders, injective success bound, construction for every admissible subset and exact saturated success sets |

The complete temporal main/proof fragments were checked. In `computational-countermodels.tex`, the new memory-capacity subsection was audited; the other older countermodels are outside this verdict. In `TongWorld.tex`, the abstract, introduction, temporal-section transition, identifiability discussion, research/status framing, conclusion and formalization scope were checked for alignment. Hashing the entire file does not claim that unrelated physics sections were independently reviewed. The umbrella import list and pinned configuration were inspected as integration context.

## Robustness and scope

The positive-price extension is substantive. Local laws with p_v(a)≥rho>0 supply an actual triangle-cylinder mass≥rho³. Every strictly positive price vector makes any nonempty clamp set impossible at zero capacity. Nonnegative capacities preserve empty-clamp success in ordered worlds. The final `weighted_worldPosterior_selection` derives the bound 1−q0 rho³, uses actual joint-law likelihoods, and supplies both finite bounds and concentration. The score separation in the generic posterior lemmas is discharged by this operational argument.

The robustness is for independent local draws, a fixed finite law, strictly positive intervention prices, nonnegative capacities and a positive-probability zero-capacity atom. It is not robustness to every computational cost, task family or correlation structure. The paper makes these premises explicit. It does not charge the observer for finding a repair: the existential feasibility objective has full task knowledge and unrestricted search. Calling the resource “intervention control” is correct; calling it a proof of bounded-memory or bounded-computation observer advantage would not be.

The derived order is logical dependency order. Pairwise direction and pairwise comparability are premises of the tournament ensemble. The finite result selects global compatibility of those supplied directions; it does not derive directedness, sparse locality, a physical duration scale, a spacetime metric, observer existence or a universal physical law. The manuscript's revised abstract, transition to measurable time, controls, conclusion and scope table maintain that distinction.

## Quantifiers, limits and imports

- n, the prior, local laws, prices and budget law are fixed as N increases. The prior's ordered mass must be positive. No uniform concentration over N-dependent priors or models is proved or claimed.
- The formal core permits n≥1; the paper's n≥3 is a stronger safe restriction. n=1,2 have no bad worlds. Counting statements also cover the empty vertex type separately; the operational model requires a nonempty type.
- N=0 gives the empty-product likelihood one and the original prior. The geometric budget identities include t=0, t=1, zero cost and maximum feasible cost. Their probability interpretation separately checks nonnegative masses.
- All sums used for world and task normalization are finite. The limit exchanges only finite sums. No unproved infinite-dimensional, measure-theoretic or stochastic limit theorem is hidden in this mechanism.
- `TemporalSelectionMain` obtains its rate from `operationalSuccess_cyclic_bound`, not a user-supplied hgap. The explicit iid bridge is in `TemporalSelectionExperiments`, using the same score definition. Both are included in the final umbrella.
- The task-specific import closure is the reviewed module graph. Standard imported facts are finite distributivity/cardinality, natural minima, finite-order well-foundedness and recursion, elementary real arithmetic, geometric convergence and finite-sum/quotient limit rules. This review did not reprove all of mathlib. No broad-physics module is a logical dependency of the mechanism.
- A final source scan found no `axiom`, `unsafe`, `opaque`, `sorry`, `admit`, or `native_decide` occurrences in the fifteen reviewed modules. This scan is narrower evidence than a transitive environment audit. The full compiler/axiom audit remains separately reported by the parent workflow.

## Counterexample attempts and exact checks

`exact_source_checks.py` exhaustively enumerates every tournament and local task for n=1,2,3,4. It uses an independently justified repair characterization: for each state, clamp precisely the equations that state violates; every valid repair must contain those violations. Minimizing that count across all states equals the true minimum repair. It does not implement `Nat.find` or reuse the Lean recursive evaluator.

| n | Worlds | Ordered worlds | Tasks per world | Nonordered repair-count distribution |
| --- | ---: | ---: | ---: | --- |
| 1 | 1 | 1 | 2 | No nonordered worlds |
| 2 | 2 | 2 | 16 | No nonordered worlds |
| 3 | 8 | 6 | 216 | Each of 2 cyclic worlds: 212 zero-repair, 4 one-repair tasks |
| 4 | 64 | 24 | 4096 | 16 worlds: 4064 zero-repair, 32 one-repair; 24 worlds: 4024 zero-repair, 72 one-repair |

Every ordered task had repair zero, every cyclic world's failure mass exceeded the proved lower bound, the all-copy and self-parent controls succeeded, and every ordered rank represented all edges. These finite checks support the audit; the general theorem rests on the reviewed symbolic proofs.

Several assumption-removal attempts produced valid counterexamples, rather than failures of the stated theorem:

1. **Shared budget:** for n=3, each cyclic world's zero-budget success rate is 53/54. Under a fresh half-zero/half-full budget its one-task success is 107/108 and the ordered class tends to mass one. With the same marginal budget sampled only once, the uniform-prior ordered mass instead tends to (3/4)/(3/4+(1/4)(1/2))=6/7. The new SharedBudgetControl formalizes the general reason.
2. **Scarcity without a zero atom:** for n=3 and n=4 every active functional graph has at most one directed cycle (cycles have length at least three). One clamp repairs its only odd cycle. Deterministic budget one therefore makes every world succeed, even though it is less than the vertex count. The theorem's q0>0 premise is doing real work; generic “finite resource scarcity” alone is insufficient.
3. **Correlated signs with fair local marginals:** on n=3, sample candidate parents independently uniformly but choose the sign vector uniformly from 000,011,101,110. Every local parent/sign marginal has full support and each sign is fair. Yet the only possible directed cycle always has even parity, so every task is consistent and no selection occurs. This algebraically verifies why independent local laws cannot be replaced by full-support local marginals alone.
4. **Free intervention:** in a cyclic three-vertex world, a zero-priced vertex can be clamped at zero budget and breaks the only possible cycle. The positive-price hypothesis cannot simply be relaxed to nonnegative prices. The code also proves the all-zero-price control directly.
5. **N-dependent priors:** choose one good world with score one and one bad world with score p in (0,1), with good prior mass p^(2N)/(1+p^(2N)). Its selected good mass is p^N/(1+p^N), tending to zero. This does not contradict the fixed-prior theorem.
6. **Missing task diversity:** all-copy signs make the zero state a solution in every world. Both the code and manuscript include this control. Full resource capacity also makes every task feasible by clamping all vertices.
7. **Memory semantics:** if the query family separates worlds and memory has m states, every m-world subset is a possible maximal exact success set under an unrestricted decoder. The source construction is valid, including empty S and the cardinality boundaries. It does not assume the semantic class that the obstruction is intended to expose.

## Findings and resolution

Three actionable findings were sent early. All are resolved in the final reviewed snapshot:

- **F1 — formal coverage, repaired by ADD_DERIVATION.** The manuscript's lower bound p(G)≥n^(-n) originally had only the weaker all-signs-false witness (2n)^(-n) formalized. This was a coverage mismatch, not a false mathematical claim. `SelfParentProbability` now sums the full self-parent event with every sign free and proves the exact stated bound. Final reviewed SHA-256: `372b5a5143d6d14bf0e7bcd4ecc6cc7f2fd048f65d89b0853a9cd453b5f37875`.
- **F2 — scope wording, repaired by WEAKEN_CLAIM.** The abstract initially called a sampled cyclic task “unrepairable,” although all tasks admit a repair with n clamps. It now says “unrepairable within its sampled budget,” matching the theorem.
- **F3 — verification integration, repaired by ADD_REFERENCE/integration.** The initial umbrella imported none of the new modules. The final umbrella includes all reviewed temporal, control and compression modules, including SelfParentProbability. This resolves the source-coverage integration issue; completion of the ongoing full build and kernel audit is the parent's separate responsibility.

No open mathematical issue remains in the declared source scope. A release-level claim that the frozen repository has passed the full compiler and transitive axiom audits must cite the corresponding final build receipts; this review does not substitute for them.
