# Independent review of finite temporal selection

**The stated finite-model theorem is mathematically supported. No counterexample was found under its exact hypotheses. The reviewed source snapshot does not yet establish complete integrated Lean coverage of the manuscript.** The conservative gap q₀/(8n³), the sharper informal gap q₀/(2n³), exact world counts, and conditional posterior bound all have sound derivations. The physical interpretation must remain a selection theorem for the specified static consistency task.

This review read the ten requested files and the subsequently available `WeightedInterventionRepair.lean`. Exact copies and hashes are preserved. No repository file was edited and no Lean build was run. The reviewer is a fresh sibling agent, `/root/temporal_blind_review`, using the inherited model configuration; no cross-model review is claimed. The supplied draft includes a previous-review summary, which was not used as evidence. Accordingly this is an independent derivation and source audit, not a claim of zero exposure to earlier conclusions.

## Main proof assessment

The minimum is genuine. `minimumRepair` ranges over all clamp sets and all values/states, is attained by `Nat.find`, and is tied to the existential success event by `withinBudget_iff_minimumRepair_le`. It does not count only one chosen repair algorithm. The exact resource is the number of replaced equations; the cost excludes learning the instance, evaluating a policy, memory, and computation. Calling success “some allowed strategy succeeds” should continue to mean per-instance existential feasibility, with no hidden demand for a policy that must act before seeing the task or the world.

For a transitive tournament, every active parent graph is acyclic. Recursive evaluation supplies a consistent assignment without clamps, hence p_G=1 for every nonnegative budget. The source uses the actual finite parent relation to construct this assignment. There is no temporal labeling assumption in that argument.

For a cyclic tournament, choose a directed triangle a→b→c→a. The three local events (s_a,b_a)=(c,1), (s_b,b_b)=(a,1), (s_c,b_c)=(b,1) have joint probability (2n)^(-3). The three simultaneous equations imply x_a=x_a XOR 1 and are inconsistent. Unconstrained coordinates outside the triangle cannot cure the contradiction. On the independent B=0 event no repair exists. Thus failure probability is at least q₀/(8n³). Counting all four odd bias patterns gives q₀/(2n³). No factor from unrelated vertices or triangle multiplicity is needed. The argument fixes one triangle per cyclic world; it does not incorrectly add overlapping witness events.

`operationalSuccess_actual_probability` identifies the score with the sum of an indicator over the actual X,B law. Successful assignments and controllers are existential witnesses, not separately weighted worlds. `independent_all_success` derives the Nth power from the product law. Bayes' rule then sums all world likelihoods. With M=2^(n choose 2) and t=n!, the exact class mass is t/[t+Σ_bad p_G^N], so its lower bound is [1+((M−t)/t)(1−δ)^N]^(-1). The entropy factor (M−t)/t is retained. This is not a best-representation count or an optimization substituted for the full sum.

The count of ordered worlds is correct for labeled tournaments: each permutation produces a unique complete orientation, and the indegree-rank construction is its inverse. The numerical order on Fin n used to enumerate unordered pairs is harmless: both orientation bits occur in the full prior. A triangle-free tournament has rank_G(v)=indegree_G(v), with G(u,v) iff rank_G(u)<rank_G(v). This common rank works for every supported task within that world. It does not make the different ordered worlds share the same ordering of labels.

All posterior denominators are positive: there are n! ordered worlds of likelihood one. For n≥3, q₀≤1 implies 0<1−δ<1 for either stated δ. At N=0 the bound is exactly the uniform prior mass n!/M. The limit N→∞ is valid for fixed n and q. It is not a uniform statement for varying n or vanishing q₀.

## Exact independent checks

The saved script computes each task's minimum repair cost by minimizing the number of violated equations over all 2^n Boolean assignments. This is equivalent to optimization over all clamps: clamp precisely the violated equations to that assignment, and conversely every nonclamped equation must be satisfied. It therefore provides an independent route from the odd-cycle formula.

| n | Worlds | Tasks per world | Ordered worlds | Success probabilities when B=0 | Minimum-cost / odd-cycle discrepancies |
|---|---:|---:|---:|---|---:|
| 3 | 8 | 216 | 6 | 1: 6 worlds; 53/54: 2 worlds | 0 |
| 4 | 64 | 4096 | 24 | 1: 24; 127/128: 16; 503/512: 24 | 0 |

The check covered 263,872 world-task pairs. It is corroborating finite evidence; the proof above supplies the general justification. Results are saved in `exact-enumeration-results.json`.

## Strong counterexamples to broader interpretations

These are verified counterexamples to relaxed assumptions or broader conclusions, not to the stated theorem.

1. **Finite resources alone do not select order.** A tournament formed by one directed triangle and n−3 singleton blocks with every inter-block edge forward has only that possible directed cycle. Every task requires at most one clamp. With the finite budget B≡1 it has p_G=1 despite being cyclic, for every n≥3. At n=3,4,5 every tournament's active graph has at most one cycle, so B≡1 makes every world succeed. The positive zero-budget atom is not a cosmetic technical condition.
2. **A persistent random budget is insufficient.** Let n=3 and draw an observer's budget once, with P(B=0)=q₀ and P(B=1)=1−q₀, then reuse it while local tasks remain independent. For either cyclic world, the all-N success likelihood is (1−q₀)+q₀(53/54)^N. Under the uniform prior, the ordered posterior tends to 3/(4−q₀)<1 when 0<q₀<1. Fresh independent budgets per task, as the draft specifies, are essential for this proof. Merely stating that “an observer has a sampled finite budget” is too weak.
3. **Positive zero-budget marginal without independence is insufficient.** On a three-cycle set B=K*(G,X), which takes only values 0 and 1. Then P(B=0)=53/54>0, but every task succeeds. One can give ordered worlds the same budget marginal without changing their success. The necessary input is a positive joint probability of an inconsistent task with inadequate resources; independence is a sufficient way to obtain it.
4. **Repeated copies are not repeated evidence.** If all N tasks are copies of one sampled task and budget, the likelihood is p_G rather than p_G^N. Concentration does not follow. Independence is conditional on a single fixed world; redrawing the world for each task also changes the theorem.
5. **The task law matters.** If all biases are zero, the all-zero state solves every world, even at B=0. If candidates always choose themselves, all equations are constants. Conversely, at n=3 and B=0, changing success to “at least two consistent assignments” gives transitive worlds success zero and cyclic worlds success 1/54, selecting cyclic worlds. The current existence-of-any-state task is a substantive physical/modeling premise.
6. **Complete pair directions supply totality.** On a general graph, an empty edge relation makes all tasks consistent but indegrees all equal. One can derive acyclicity or a partial order from suitable consistency tasks; the unique total ordering of a tournament additionally uses its complete orientation of every pair.
7. **Positive prices cannot be weakened arbitrarily.** In a single-triangle-block world, make one triangle vertex's override free. That free clamp repairs every possible inconsistent cycle at zero budget, so the cyclic world has p_G=1. Negative prices outside a triangle can likewise subsidize a positive-cost triangle intervention unless nonnegativity is imposed globally.
8. **Finite-N selection is not deterministic order.** Every world has positive one-task success: the all-zero bias event has probability 2^(-n) and needs no repair. Hence every world has positive posterior for every finite N. All n! ordered worlds have exactly equal likelihood; the model preserves their relative prior weights and does not identify one privileged ordering or a physical direction of time.

## Weighted extension

The proposed extension is valid for fixed finite positive prices π_v>0, nonnegative sampled budgets, and the same independence assumptions. For any nonempty finite clamp set C, Σ_(v∈C)π_v>0; at budget zero only C=∅ is affordable. The ordered-world argument uses C=∅ and succeeds for every B≥0. The odd-triangle cylinder fails when B=0. Thus the conservative gap is uniformly q₀/(8n³) over the entire positive price cone, without requiring prices bounded below by a common constant.

The new local weighted file correctly expresses this logic through `weightedWithinBudget_zero_iff`, `acyclic_weightedWithinBudget`, and the odd-triangle obstruction. It also correctly uses total price, rather than n, for a sufficient full-repair budget. For arbitrary prices it is false that B=n necessarily pays for all n clamps. No such full-budget assumption is needed for the gap. If one states the minimum weighted cost explicitly, it must be the minimum over the finite family of repairable clamp sets, not `Nat.find` applied to real-valued costs. A valid sharper expression is the sum, over odd cycles, of the cheapest price on each cycle; this expression is not needed for the zero-budget theorem.

A useful distinct extension would replace the atom by P(B<min_v π_v)>0 for each fixed positive price vector. The same proof works with that lower-tail probability. Such a bound is not uniform over arbitrarily small positive price vectors without a zero atom.

## Formalization coverage and concrete blockers

The requested source snapshots provide direct Lean statements for actual minimum cardinality, budget feasibility equivalence, acyclic repair, odd-triangle impossibility, normalized finite trial and budget laws, the conservative score gap, perfect-success iff triangle-free, common-order construction, exact tournament and ordered-world counts, generic independent repetition, generic posterior bounds, and generic convergence. No `sorry`, `admit`, or declared `axiom` was found in those reviewed source files. This textual check is not a kernel certificate and does not audit every transitive mathlib dependency.

The following closure items remain on this snapshot:

- **Formal integration, core claim:** instantiate the joint task space X×Fin(n+1), its normalized law, and its success event for each actual `TournamentWorld n`; prove that the conditional finite joint mass equals the defined `worldPosterior`; specialize its bound to the uniform prior and replace the two class masses by n! and 2^(n choose 2)−n!. The generic results establish the ingredients but a theorem with all these objects connected is not present among the reviewed files.
- **Formal weighted extension:** define the weighted actual experiment score and prove its ordered score, cyclic gap, and posterior specialization. The reviewed weighted repair file proves local feasibility/obstruction statements only.
- **Manuscript-wide formal coverage:** the exact count of odd cycles, the sharper factor 2, the finite logarithmic threshold, cycle polynomial, single-triangle-block lower bound and count, and bounded log-weight perturbation asymptotics have valid informal arguments here, but they are not established by the supplied Lean modules. They must remain explicitly informal until formalized, or be omitted from a claim that all manuscript mathematics is kernel checked. The core conservative theorem does not depend on the odd-cycle-count formula.
- **Verification evidence:** no new build or `#print axioms` run was performed in this review. Any final kernel-check claim must identify the subsequently built source versions and their build result. A later source change makes this snapshot review historical, not a review of that new source.

## Physics and circularity assessment

No mathematical circularity was found: no rank or target ordering enters the random local trial law; the rank is constructed only after the consistency gap identifies triangle-free worlds. However, the model supplies directed local mechanisms, tournament completeness, a particular XOR task ensemble, surgical intervention semantics, an independent budget law with q₀>0, and repeated success conditioning. These are substantive premises, and the counterexamples show their role.

The exact conclusion is concentration on worlds whose supported static constraints admit a common ordinal dependency rank. “Progress” means a strict rank inequality along an active edge; the equations do not define an actual temporal update process. Calling it physical causal order requires an additional interpretation of the input edges as causal mechanisms. The theorem supplies no metric duration, equally spaced ticks, dynamical arrow, Lorentzian geometry, observer phenomenology, or derivation that physical observers follow this task/budget law. Counting N independent tasks does not introduce a fundamental clock, but neither does independence itself construct physical time.

There is no conflict with `CompressionObstruction.lean`: unrestricted finite memory alone has no semantic preference, whereas the new theorem introduces a concrete task whose feasibility distinguishes cycles from acyclic dependence. A defensible claim is that this is one explicit model in which a stated resource-limited consistency task produces an ordinal ordering preference. A universal consequence of finite observer resources is refuted by the counterexamples above.
