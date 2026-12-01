# Independent source review: time and finite geometry

Review date: 2026-12-01. Reviewer: a fresh independent sub-agent, with the assigned sources and task only. This is a mathematical and statement-to-manuscript audit, not an independent compiler or kernel audit. The parent reported successful compilation on pinned Lean 4.19/mathlib and standard theorem axioms; those reports were not used as a substitute for checking the mathematics. No repository source or shared manuscript was edited by this reviewer.

## Round 1 verdict

**PASS: no blocking mathematical defect or claim mismatch found in the 14 public theorem statements and the supplied derivation.** The proof arguments genuinely establish the advertised finite and algebraic results under their explicit hypotheses. Two useful scope observations and one pre-existing documentation defect are recorded below. This verdict applies only to the hashed snapshot in this round; a subsequent revision needs its own delta review.

The review covered both new modules, their two public finite-set definitions, the relevant definitions and lemmas in `Time.lean` and `Causal.lean`, and every subsection of `paper/derivations/time-geometry.tex`. The source contains no `sorry`, `admit`, user-added `axiom`, or `unsafe` declaration in the new modules.

## Statement coverage

| Theorem | Source line | Manuscript lines | Assessment |
|---|---:|---:|---|
| `shared_clock_of_minors` | ClockStructure 12 | 4–15 | Exact explicit reconstruction at a nonzero pivot; correct for arbitrary index types. |
| `shared_clock_unique_scale` | ClockStructure 24 | 17–23 | All factorizations of the same nonzero matrix are proportional; reciprocal duration scaling and conditional positivity are correct. |
| `shared_clock_additive_positive` | ClockStructure 66 | 25–31 | Correct inheritance of the supplied positivity/additivity; see the total-composition scope observation below. |
| `continuous_stationary_clock_affine` | ClockStructure 84 | 36–49 | Full-real-domain continuous Cauchy argument, with the correct explicit slope and intercept. |
| `increasing_stationary_clock` | ClockStructure 101 | 50–55 | Strict monotonicity gives a positive slope; it does not assert positive clock values on all real inputs. |
| `finite_dag_longest_paths` | ClockStructure 111 | 60–86 | Constructs attained longest depths from finite transitive-closure acyclicity and proves pointwise and supremum minimality. |
| `null_lattice_rectangle_card` | FiniteGeometry 66 | 104–114 | Correct even-even plus odd-odd count on the inclusive rectangle. |
| `null_lattice_rectangle_card_closed` | FiniteGeometry 114 | 115–119 | Correct for arbitrary nonnegative bounds, including unequal-parity bounds. |
| `lattice_diamond_card_null` | FiniteGeometry 127 | 91–102 | Correct finite bijection with equal-parity null coordinates and a valid integral inverse. |
| `lattice_causal_diamond_card` | FiniteGeometry 160 | 121–126 | Correct inclusive count with integer floor and finite boundary correction. |
| `lattice_diamond_area_error` | FiniteGeometry 175 | 127–136 | Both bounds and both endpoint degeneracies are correct. |
| `lattice_diamond_relative_error` | FiniteGeometry 196 | 137–145 | Denominator positivity is established; bound is uniform for each fixed interior cone. |
| `normed_proper_interval_superadditive` | FiniteGeometry 233 | 150–171 | Correct for any normed additive commutative group, hence for all Euclidean spatial dimensions. |
| `finite_proper_interval_maximal` | FiniteGeometry 257 | 173–189 | Correct finite-family inequality; a one-segment path attains the upper bound in the manuscript's path class. |

## Focused mathematical checks

### Finite DAG construction and quantifiers

`DependencyPath.source v` in `Time.lean:10` means a zero-edge path at any vertex; it does not require that the vertex have no incoming edge. This is a conventional path definition despite the constructor name. `extend` adds one directed edge, so the final index is an edge count. Acyclicity is the absence of a nonempty transitive-closure path from a vertex to itself, not merely the absence of self-loops or two-cycles.

The finite transitive closure is a strict order and therefore well founded. The proof then transfers well-foundedness to `edge`; this does not assume any desired depth function. At a fixed vertex, the proof's finite supremum includes zero for non-predecessors and predecessor maximum plus one for predecessors. If a maximizing entry is a non-predecessor, the entire supremum is zero, which correctly supplies a zero-edge path. If there is any predecessor, its entry is positive, so this case cannot incorrectly suppress an incoming path.

The theorem's conclusion does not literally include `forall m, DependencyPath edge v m -> m <= depth v`, but its attained-path and feasibility clauses imply this immediately by `path_depth_bound depth`. Thus the formal conclusion really does describe a longest path, rather than only an attained feasible label. The final universal comparison is nonvacuous because `depth` itself is feasible. Supremum minimality follows from pointwise minimality.

An empty vertex type is covered: its depth function exists, all pointwise predicates are vacuous, and the natural-number finite supremum is zero. Isolated vertices get zero. No hidden nonemptiness hypothesis is introduced: the proof uses `v` to establish nonemptiness only inside the local argument for an existing vertex. Natural-number labels matter; unrestricted integer labels could be shifted arbitrarily downward. Finiteness also matters: the acyclic successor graph on the integers has paths of unbounded length ending at each vertex. The manuscript states both relevant restrictions explicitly.

### Factorization, degeneracy, and stationary clocks

The minor used for reconstruction gives `M a i * pivot = M a i0 * M a0 i`, with the correct sign and index order. The nonzero pivot allows division, ensures nonempty index types through the chosen indices, and forces the needed reference factors to be nonzero. Rows and columns away from the pivot may vanish without breaking uniqueness.

The uniqueness theorem quantifies over both full factorizations and concludes a common nonzero multiplier. Although its syntax uses an existential rather than `ExistsUnique`, the multiplier itself is uniquely determined: reference-row equality forces `c = r' a0 / r a0`. Thus the manuscript's uniqueness wording is justified. Negative multipliers remain allowed in the unoriented result; the conditional positivity clause correctly removes them when both reference rates are positive. If the pivot assumption is removed, the singleton zero matrix has factorizations `(r,t)=(0,1)` and `(1,0)` which are not related by any nonzero rate scaling. The manuscript explicitly separates the zero matrix.

For stationary increments, the normalized additive map is `f - f 0`. Continuity makes it real-linear, yielding slope `f 1 - f 0`, with constants and negative slopes allowed in the first theorem. Strict monotonicity removes the zero and negative slopes in the second. The argument neither proves stationarity from matrix rank nor transfers a full-domain functional equation to an unspecified local interval. The manuscript accurately states these boundaries.

### Lattice rectangle, reachability, and exact count

The original lattice admits stay, left, and right edges. Because stays are allowed, every integer spatial displacement in the cone is reachable; there is no extra reachability parity condition on `(N,J)`. The equal-parity condition appears only when representing integral `(n,j)` in null coordinates. These two facts are distinguished correctly.

The four cone inequalities imply `0 <= n <= N` and `-N <= j <= N`, so the ambient finite box in `latticeCausalDiamond` excludes no valid nodes. They are equivalent to the rectangle bounds on `u=n+j`, `v=n-j`. The causal-endpoint hypotheses ensure the two bounds `N+J` and `N-J` are nonnegative; therefore their `toNat` conversions do not silently truncate a negative bound. Equal parity makes the inverse `(n,j)=((u+v)/2,(u-v)/2)` integral and exact.

For a general rectangle, the even and odd counts are correct at zero bounds as well as positive bounds. The checkerboard imbalance is one only when both side bounds are even; otherwise it is zero. Hence the compact formula really holds without an endpoint-parity hypothesis. In a diamond, `(a+1)(b+1)+1 = N^2-J^2+2(N+1)`, giving the stated floor formula.

The exact real correction is `N+1-((N-J) mod 2)/2`, since integer squares have the same parity as their bases. Thus the lower and upper error bounds are valid; the lower bound need not be attained at every fixed `N`. Null endpoints have `N+1` nodes despite zero area, and coincident endpoints have one node. The relative-error theorem has `N>0` and fixed `0<=rho<1`, which jointly give a strictly positive area. For `N>=1`, its bound is at most `4/((1-rho^2)N)`, establishing the claimed order uniformly in `J`. This statement correctly excludes a null or shrinking-cone limit; for example `J=N-1` has area comparable to its boundary correction and relative error tending to one.

### Proper duration in all spatial dimensions

The hypotheses `norm x <= t` and `norm y <= s` already imply nonnegative time components and all necessary radicands. The proof first applies the scalar null-coordinate reverse triangle inequality to the norms, then uses the ordinary norm triangle inequality. Squaring the norm comparison preserves its direction because both sides are nonnegative. This uses no Euclidean-specific identity and no dimension bound.

The finite induction explicitly proves that the remaining sum of segments is future causal. Empty families give equality zero, zero-duration segments necessarily have zero spatial displacement, and null segments are permitted. A finite set of indices does not lose repeated segment vectors: different indices may carry identical `t` and `x` values. Order of the finite family is immaterial to the endpoint displacement and summed duration, and any polygonal path supplies such an indexed family.

The displayed upper bound is attained by the single segment with total displacement, whose causality has already been established. In the manuscript's real normed vector space, it also gives a literal straight interpolating path. Thus saying the straight displacement maximizes duration is justified, even though the theorem is expressed as an inequality rather than an optimization datatype. The formal theorem's weaker `NormedAddCommGroup` assumptions are a valid generalization, not a hidden strengthening.

The result does not claim uniqueness of the maximizer, a characterization of equality, or a theorem about arbitrary continuous curves. In a non-strictly-convex norm, noncollinear segments can tie the straight path; this does not affect a non-unique maximum. The manuscript limits the Minkowski interpretation to the Euclidean norm and explicitly leaves continuous-curve extensions to further work. Restoring `c` and reversing the inequality under a nonpositive action coefficient are immediate mathematical corollaries in the prose, rather than separate finite-family Lean declarations.

## Nonblocking findings and scope observations

1. **Total positive composition is a genuine restriction, not an error.** `ClockStructure.lean:67–76` uses a total `join : I -> I -> I`, strictly positive reference durations for every interval, and additivity for every pair. Such a nonempty composition-closed index type cannot be finite: repeatedly joining a positive interval produces unbounded durations. It also cannot include a zero-duration identity. The manuscript's stated positivity/additivity assumptions are compatible with this result, so this is not a false theorem or current claim mismatch. A relation of composable triples with nonnegative durations and one positive pivot would cover finite samples, partial interval concatenation, and zero intervals more broadly. The parent has elected to implement that enhancement; its revised statement is outside this round's hashes.

2. **Some elementary consequences remain prose consequences.** Unit reference rate, uniqueness of the numerical scaling constant, parity-explicit real correction, singleton attainment, physical-unit rescaling, and finite-family action reversal are mathematically supported by the proved results and definitions, but are not all individually named Lean conclusions. Describing the complete prose derivation as literally kernel-certified line by line would overstate the coverage. The current theorem statements themselves are correctly scoped.

3. **Pre-existing documentation defect outside the new proofs.** `Causal.lean:103` describes `null_boundary_invariant` as invariance of the future null cone under positive reciprocal scalings. Its actual statement assumes only `a*b=1` and proves invariance of `u*v=0`. This is a correct theorem about the full null boundary, but it does not establish preservation of future orientation. For example `a=b=-1` sends `(u,v)=(1,0)` to `(-1,0)`. Neither new module depends on that theorem, and the reviewed derivation makes no corresponding overclaim. A future documentation edit should describe the full null boundary, or a separate cone theorem should add positivity and nonnegative-coordinate predicates.

## Independent executable cross-checks

Read-only Python enumeration checked exact integer arithmetic rather than floating-point approximations:

- 2,601 inclusive rectangles, all `0 <= a,b <= 50`: direct parity count equals both displayed formulas.
- 1,681 diamonds, all `0 <= N <= 40` and `-N <= J <= N`: the finite-set cone definition equals independently constructed stay/left/right reachability at both ends; the null-coordinate image equals the parity rectangle; the exact count and parity correction agree.
- 1,100 topologically ordered DAGs with zero through five vertices: direct path-length sets have attained maxima satisfying every edge constraint. This covers all forward-edge subsets for these vertex counts; it is a finite sanity check, not a replacement for the well-founded proof or a universal compiler check.

All checks passed. Representative counts were `(N,J,count)=(0,0,1),(1,0,2),(1,1,2),(1,-1,2),(2,0,5),(2,1,4),(2,-1,4),(2,2,3),(2,-2,3)`.

## Reviewed source hashes: round 1

SHA-256, repository root `/Users/stone/projects/tongWorld`:

| Source | SHA-256 |
|---|---|
| `TongWorld/ClockStructure.lean` | `20c3b42a179ae5400f4b2c6a24ee6d01f8b6f57af35da7eb79992be6266b94b9` |
| `TongWorld/FiniteGeometry.lean` | `67cb2f6116b87ca4fed74bbbe58451c9d5e80b2fb5724c9acafbe2b6e6d7b07f` |
| `TongWorld/Time.lean` | `4e3a3fa6eb0b729dd9c1fbb59935f9b0262a84c7fc1bbe3306354a7fcb11a0e6` |
| `TongWorld/Causal.lean` | `e4b29e31b4c38b0b35787e4a6bece6394c0b02b76abebb2cd0e2ec2eebafd964` |
| `paper/derivations/time-geometry.tex` | `f7dc62a695339a8b6e2baad0013c1bc3205d1c12c101af4489b0230e5cd3927a` |

The source lines cited above refer to precisely this first-round snapshot.

## Round 2 delta review and final verdict

**FINAL PASS: no blocking mathematical defect or manuscript mismatch in the revised snapshot.** The first-round total-composition restriction has been removed by broadening the model. The pre-existing `Causal.lean` documentation observation remains outside the new proof results.

I independently reread the revised `shared_clock_additive_positive` statement and proof, its documentation, and the corresponding manuscript paragraph. A source comparison against the first-round contents confirmed that the only `ClockStructure.lean` changes were that declaration's documentation and statement; its proof and the remaining suffix were unchanged. The finite-geometry and dependency-source hashes are unchanged.

The revised theorem, beginning at `ClockStructure.lean:67`, assumes a composition relation `join : I -> I -> I -> Prop`, nonnegative reference-row responses, a positive pivot, positive reference-column responses, and additivity conditional on `join i j k`. Its conclusion supplies positive rates, nonnegative durations, the full factorization, and the same conditional additivity. The proof still chooses `r a = M a i0 / M a0 i0` and `t = M a0`; consequently every asserted property follows directly from the supplied premise or the reconstruction lemma. No premise granting the desired factorization has been introduced, and no totality premise is hidden in the relation.

The manuscript now says the composition may be partial and that zero-duration identity intervals are included. This is accurate as a supported class of examples; the theorem does not infer composition identity laws, associativity, existence of a composition, or functional uniqueness of its result from durations. A partial operation is a special case of the more general relation used in Lean. The positive reference column includes the pivot entry, so the manuscript still supplies the positive-pivot premise even without restating it separately in that paragraph.

To check the revised hypotheses are jointly satisfiable in the intended previously excluded case, I constructed a finite exact model: interval indices `{0,1,2}`, durations `(0,1,2)`, two rates `(1,2)`, responses `M(a,i)=r(a)t(i)`, pivot `(a0,i0)=(0,1)`, and `join(i,j,k)` iff integer `i+j=k` within the finite set. It has a zero-duration two-sided identity, the nontrivial composition `1+1=2`, a positive pivot and reference column, nonnegative reference row, and all vanishing minors and conditional additive equations. Exact Python checks of every finite instance passed. This is a consistency/example check; the revised universal proof remains the direct algebra described above.

The parent reports that the updated clock module and manuscript compile successfully. I did not rerun either compiler, install a toolchain, or rely on those reports for this semantic verdict.

### Reviewed source hashes: final snapshot

All hashes below were recomputed independently from the files after the revision:

| Source | SHA-256 |
|---|---|
| `TongWorld/ClockStructure.lean` | `1eae57917dfc791907cf265b5d1b18bdcb990209729376a99d809f2760404d66` |
| `TongWorld/FiniteGeometry.lean` | `67cb2f6116b87ca4fed74bbbe58451c9d5e80b2fb5724c9acafbe2b6e6d7b07f` |
| `TongWorld/Time.lean` | `4e3a3fa6eb0b729dd9c1fbb59935f9b0262a84c7fc1bbe3306354a7fcb11a0e6` |
| `TongWorld/Causal.lean` | `e4b29e31b4c38b0b35787e4a6bece6394c0b02b76abebb2cd0e2ec2eebafd964` |
| `paper/derivations/time-geometry.tex` | `8a93d8e074fd5839dfdbfec69ca150cf12489a51d68fa1dbf7cf22af53a5d958` |
