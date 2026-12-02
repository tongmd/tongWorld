# Proof skeleton for the reviewed snapshot

Reviewer: `/root/temporal_blind_review`. Inputs and exact hashes are in `input-hashes.json`; immutable copies are in `inputs/`. This is a direct mathematical and source audit; no Lean build was requested or run.

## Quantified model

Fix an integer n≥3. V=Fin n, W is the finite type of all tournaments on V, and T⊆W is the triangle-free class. A task X∈(V×Bool)^V has independent uniform local coordinates; its mass is (2n)^(-n). Set parent_G,X(v)=s_v if G(s_v,v), and none otherwise. The equation at v is x_v=x_parent(v) XOR b_v, or x_v=b_v when parent is absent.

An admissible control is any clamp set C⊆V and constants c:V→Bool. The success event is existential over all C,c,x satisfying the replaced equations, with |C|≤B. K*(G,X) is the attained minimum cardinality of such a C. No computation, sensing, description-length, or physical duration bound is imposed.

Each task samples B∈{0,…,n} independently of X and independently afresh across repetitions, with q_b≥0, Σq_b=1, q_0>0. G is sampled once from the uniform prior and held fixed across all N tasks. Let p_G=P(K*(G,X)≤B). N→∞ is taken with n and q fixed.

## Dependency DAG and load-bearing microclaims

1. **Existence and actual minimization.** Clamping all n equations to any prescribed state gives a repair. Nat.find over all feasible clamp cardinalities is attained and is ≤n. `WithinBudget` iff K*≤B. Source: `InterventionRepair.lean`, definitions and theorems through `withinBudget_iff_minimumRepair_le`.
2. **Acyclic consistency.** For any finite acyclic parent graph, well-founded recursion evaluates the Boolean equations and proves K*=0. Any subgraph supported by an acyclic tournament inherits acyclicity. No preassigned coordinate is used in this recursion.
3. **Tournament dichotomy.** Tournament completeness + asymmetry + no loops imply triangle-free iff transitive, hence triangle-free implies no directed cycle of any length. Negating triangle-free supplies a concrete directed triangle with three distinct vertices.
4. **Odd-triangle contradiction.** XOR around the unchanged triangle cancels state variables. Odd parity yields 0=1; any repair must touch at least one triangle vertex. With B=0 no clamp is possible.
5. **Actual cylinder probability.** Prescribe at the three vertices the predecessor on that directed triangle and bias=true. Their independent probability is (1/(2n))^3=1/(8n³); all other coordinates are unrestricted and sum to mass one. Independence of B gives joint failure mass q_0/(8n³).
6. **Operational success law.** Sum the indicator of `WithinBudget` over X,B with mass P(X)q_B. Equivalently average the budget tail P(B≥K*). Each X,B is counted once, irrespective of how many repairs or assignments exist.
7. **Uniform score gap.** By 2+3, p_G=1 for G∈T. By 3–6, 0≤p_G≤1−δ for G∉T, where δ=q_0/(8n³)>0. Normalization implies q_0≤1 and thus 0<1−δ<1.
8. **Exact world counts.** An actual equivalence with bits on unordered pairs gives |W|=2^(n choose 2). Incoming-neighbor rank gives an equivalence T≃Perm(Fin n), hence |T|=n!. Label order enumerates pairs but does not constrain their orientations.
9. **Repeated experiment likelihood.** Conditional on the same G, the product law on N fresh (X,B) pairs gives P(all N succeed|G)=p_G^N. This is a product-sum identity, not an assumption that repeated evidence has exponential weight.
10. **Actual conditional posterior.** Divide the joint mass of G and all-success by evidence. Evidence is positive because |T|>0 and every G∈T has likelihood one. Summation over W gives P_N(T)=n!/[n!+Σ_(G∉T)p_G^N]. By 7+8 this is at least [1+((2^(n choose 2)−n!)/n!)(1−δ)^N]^(-1).
11. **Constructed coordinate.** In a transitive tournament, Pred(u) is a strict subset of Pred(v) when G(u,v). Rank=|Pred| therefore strictly increases along every edge, is injective, lies in {0,…,n−1}, and is surjective. Conversely rank(u)<rank(v) forces G(u,v) by completeness. Every supported parent edge has the same rank increase, for every task in that world.
12. **Weighted extension.** For fixed prices π_v>0 and nonnegative budget B, a zero-cost clamp set is necessarily empty. Acyclic worlds succeed with the empty set for every B≥0; the same odd-triangle cylinder fails at B=0. Thus 7–11 carry over with the same δ when B is independently redrawn with zero atom q_0. No uniform positive lower bound on prices is needed for this zero-atom argument.

Graph: (1,2,3)→ordered score; (1,3,4,5,6)→cyclic gap; (7,8,9,10)→posterior; (3,11)→rank; (4,5,12)→weighted gap. No dependency returns from the constructed rank or target posterior to the local trial distribution, so no mathematical circularity was found.

## Sharper optional microclaims

There are four odd Boolean patterns on a triangle, each disjoint and of probability 1/(8n³). Their union gives δ_sharp=q_0/(2n³). In an indegree-at-most-one graph, different cycles are vertex-disjoint. One clamp per odd cycle is necessary and sufficient, so K* equals the number of odd cycles. These claims have valid informal arguments; the requested snapshot does not contain a general odd-cycle-count formal theorem or a four-pattern sharp cylinder theorem.

## Open integration obligations in the reviewed files

The snapshot contains generic `independent_all_success`, `worldPosterior_lower_bound`, actual one-task `operationalSuccess_actual_probability`, and exact cardinality theorems. It does not yet contain one specialized theorem joining the actual joint experiment law to the uniform tournament posterior with the exact combinatorial factor. This is a formal integration obligation, not a discovered false mathematical claim. The weighted local repair file likewise does not itself define the weighted experiment probability or prove its posterior. Build verification is outside this review.
