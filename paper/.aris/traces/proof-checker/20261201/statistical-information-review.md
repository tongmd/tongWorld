# Independent actual-source review: statistical structure and information bounds

Review status: **PASS for mathematical correctness and claim alignment within the declared scopes. Documentation finding D01 is CLOSED by the hash-specific final addendum below.**

This is an independent semantic source review by the finite-clock subagent, which did not implement either reviewed module. The review used the actual files in `/Users/stone/projects/tongWorld`, not proposed theorem summaries. It includes definitions, complete proof bodies, load-bearing local dependencies, corresponding derivation appendices, the main-paper claims, and `paper/PROOF_SKELETON.md`. No source files were changed. The root agent separately reports that the full 14-module/170-theorem build and axiom audit passed; that compiler execution is not represented as an independently rerun build in this report.

## 1. Exact scope and dependency map

The review concerns `TongWorld/StatisticalStructure.lean` and `TongWorld/InformationBounds.lean`, together with the P03, P09–P11, and P34 entries of the manuscript ledger. All their public declarations are in namespace `TongWorld`.

- Positive reference weights and fixed real energies define actual finite Boltzmann weights, a positive partition function, normalized Gibbs masses, a moment-ratio mean, and squared-deviation variance.
- Termwise differentiation of the actual exponential weights yields the full moment derivative recurrence. This gives the log-partition derivative, the mean derivative, and the second log-partition derivative. Nonnegative squared-deviation variance gives global mean monotonicity and log-partition convexity.
- The Gibbs identity and the independently proved finite KL inequality/equality case yield the unique global minimizer on the whole candidate simplex. Counting-measure reference weights then give the actual entropy derivative.
- Exact exponential-moment algebra and an eventwise exponential comparison give the tail bound.
- Arbitrary typewise sublinear remainders and a strict score gap give vanishing actual weight ratios. The proved pivot normalization identity and finite sum limit give concentration of actual normalized mass.
- Interior entropy derivatives plus closed-interval continuity give concavity of the modified binary entropy. Symmetry and midpoint concavity give the quadratic entropy deficit including endpoints. Conversion from nats to bits gives a power bound from the explicitly assumed recursive entropy budget; unbounded growth of a real base above one gives the squared CHSH bound.

There is no dependency cycle or use of a theorem conclusion as an unlabelled premise in these paths. No `sorry`, `admit`, custom `axiom`, unsafe implementation escape, or external proof replacement was found in the two reviewed modules.

## 2. StatisticalStructure: obligations discharged

### Actual derivatives and probability semantics — PASS

`thermalMoment_hasDerivAt` differentiates the explicitly defined finite sum `Σ prior_i exp(-β E_i) E_i^k`; it does not assume differentiability or the intended derivative. The result is `M'_k=-M_{k+1}` for every natural `k` and real `β`. The reference weights and energies are fixed parameters of the function being differentiated. No parameter-dependent prior or energy is silently permitted, and no infinite sum/derivative exchange occurs.

`thermalPartition_pos` requires a finite nonempty support and strict positivity of every reference weight. Thus every denominator and log argument used by the substantive Gibbs results is positive. `thermalLaw_moment`, the proved normalization, and `thermalVariance_expansion` identify the mean and variance with the actual normalized Gibbs masses. Variance is defined by nonnegative weighted squared deviations, rather than merely declared to equal the desired second-moment expression.

The quotient and logarithm rules yield exactly
`(log Z)'=-M1/M0`, `m'=-[M2/M0-m^2]`, and `(log Z)''=v`.
The second derivative theorem explicitly identifies the first derivative as a function for all real arguments before differentiating it. Global `Antitone` and `ConvexOn ℝ Set.univ` conclusions then use the proved differentiability and derivative signs. A local sign statement has not been mislabeled as an already established global result.

### Variational objective, candidate zeros, and prior normalization — PASS

`prior_gibbs_variational` is an algebraic identity for normalized candidates. The nonnegativity hypothesis enters where needed, in `prior_gibbs_unique_minimizer`. That theorem uses the actual KL equality condition and establishes equality if and only if the candidate is the Gibbs law; it does not assume stationarity or minimization.

Reference masses must be strictly positive. Candidate probabilities may vanish. In the imported local `Variational.lean`, the scalar KL lower bound and strictness proof explicitly split the zero-candidate case, where the multiplier makes `0 log 0` zero. They never interpret a zero reference mass as finite-energy positive support. The derivation appendix states this support convention and explicitly distinguishes normalized priors from unnormalized reference weights. A global rescaling of the reference measure shifts the objective/minimum by the retained additive constant and leaves the Gibbs law unchanged.

### Entropy response and finite tails — PASS

`thermalEntropy_identity` and `thermalEntropy_hasDerivAt` concern the actual `finiteEntropy` of the Gibbs law with reference weights identically one. The derivative identity holds for every real β. Only `thermalEntropy_deriv_nonpos` additionally requires β≥0. The appendix explicitly supplies the missing expected-log-prior term for a nonuniform reference measure; the main text does not promote the uniform-reference entropy law to arbitrary priors.

The exponential-moment identity is an equality for the displayed finite sum. Its tail consequence supplies positive reference weights, nonnegative tilt `t`, and the explicit pointwise condition `a≤E_i` on the chosen finite subset. The proof's inequality directions are correct: exponentiation preserves `t a≤t E_i`, multiplication uses nonnegative normalized masses, and extension from the subset to the full support adds nonnegative terms. Division uses strictly positive `exp(t a)`. The optimizing tilt is not assumed to exist.

### Arbitrary o(N) concentration — PASS

The current source contains the full result `extensive_score_concentration`, not only a limit lemma whose hypothesis already assumes vanishing ratios.

The quantified setting is a **fixed finite type** `I`, fixed positive `prior : I→ℝ`, fixed real `score : I→ℝ`, and `remainder : I→ℕ→ℝ`. The hypothesis is separately `remainder i n / n → 0` for every fixed type. The strict maximal-score hypothesis holds for every competitor. The pivot itself establishes nonemptiness; there is no problematic empty-support concentration case.

`extensive_exp_vanishes` derives exponent convergence to negative infinity by factoring `n δ+r_n = n(δ+r_n/n)` eventually for n≥1. The right factor tends to a strictly negative constant. The proof does not assume boundedness or convergence of `r_n` itself. The value of Lean's quotient at n=0 affects only a finite prefix and is explicitly avoided in the factorization. Differences of two sublinear remainders remain sublinear. Multiplication by fixed prior odds preserves the zero limit.

The actual positive weight at the pivot is proved nonzero. `normalize_at_pivot` proves the finite normalization identity; `finite_ratio_concentration` is then applied only after the actual competitor ratios have been proved to vanish. Finiteness justifies passing the limit through the competitor sum; no uniformity in an increasing family of types is claimed or needed.

The main proposition writes eventual exponential asymptotics, whereas the Lean theorem uses an exact exponential representation at every natural index. These are equivalent for the claimed limit after modifying a finite prefix: set a_i=1 and r_i(N)=log Z_i(N)-N s_i on the eventually positive tail. This finite-prefix identification is a mathematical interpretation step, not a separate formal declaration. The main paper's additional log-odds asymptotic is an immediate manuscript calculation; the ledger's FORMAL entry specifically describes normalized concentration. For the compatibility application, the appendix explicitly removes p_i=0 before using finite real `log p_i` scores. There is no application of Lean's totalized `Real.log 0` as a physical score.

## 3. InformationBounds: obligations discharged

### Binary entropy through endpoints — PASS

The underlying Mathlib 4.19 source was inspected directly. `Real.binEntropy p` is the usual natural-log Bernoulli entropy on [0,1], has values zero at both endpoints, equals `negMulLog p + negMulLog (1-p)`, is continuous, and satisfies the symmetry and midpoint-value identities used here. The global real extension outside the probability interval is not used to assert a probability theorem.

The private first/second derivative lemmas require p≠0 and p≠1. `entropyQuadratic_concave` applies them only on `interior(Icc 0 1)=(0,1)`. Its second derivative is exactly
`4-1/(1-p)-1/p = -(2p-1)^2/[p(1-p)]≤0`, with a positive interior denominator. Continuity is separately supplied on the closed interval. Thus the proof does not differentiate at p=0 or p=1 and does not use the totalized `deriv` junk values there.

Midpoint concavity is used in the correct direction: symmetry makes the average of g(p) and g(1-p) equal to g(p), which is bounded above by g(1/2)=log 2. This proves `2(p-1/2)^2 ≤ log 2-h(p)` for **0≤p≤1**, endpoints included. The substitution p=(1+z)/2 uses **−1≤z≤1**. Division by log 2 is justified by its strict positivity, preserving the inequality and producing precisely `z²/(2 log 2)` in bits.

### Downstream information-causality implication — PASS, conditional scope

`information_causality_entropy_power_bound` assumes |E|≤1 and the explicitly displayed entropy budget for **every natural k**, then proves the corresponding power bound for arbitrary k. It proves |E^k|≤1 before applying binary Pinsker and multiplies only by nonnegative 2^k. The identity `(2E²)^k=2^k(E^k)^2` is exact, and the final multiplication by `2 log 2` preserves order.

`information_causality_from_binary_entropy` feeds this proved uniform power bound into the local `Quantum.lean` theorem. That dependency proves, by Bernoulli growth and an Archimedean choice of a natural exponent, that a base above one cannot have all its nonnegative integer powers bounded by one finite real constant. No conclusion about all k is inferred from finitely many tested k. The result is `(4E)^2≤8`, equivalent to the stated absolute CHSH bound in the isotropic one-parameter family.

The recursive independent-box construction, its success probability E^k, the reduction of operational information causality to the entropy budget, and quantum attainability are **not proved by these Lean declarations**. This is explicitly stated in the module, derivation appendix, and P34 ledger entry. The mathematical implication from the entropy budget is substantive and not described as deriving that budget from observerhood. The paper expressly avoids claiming that this selects the whole quantum correlation set. Its full operational interpretation remains conditional.

## 4. Degeneracy and counterexample checks

These checks were done symbolically from the actual definitions, not used as substitutes for proofs.

- Constant energies E_i=c give v=0, constant mean c, and affine log Z. All sign conclusions are non-strict as required. A singleton support is consistent; an empty support is excluded from normalized Gibbs conclusions.
- Nonuniform-reference entropy can increase even at β=0: energies (0,1), priors (1,9) give p_1=9/10, p'_1=−9/100, and H'(0)=(9/100)log 9>0. This would refute an unrestricted `H'=−βv`; the actual theorem correctly fixes counting-measure reference weights.
- t=0 gives the trivial tail bound one, and the empty selected subset has mass zero. Real negative energies do not cause divergence because all sums are finite.
- Unbounded oscillatory sublinear remainders, such as sqrt(N) times a bounded oscillatory sequence, satisfy the declared concentration premise. Linear remainders that cancel a score gap do not satisfy it.
- Two equal-score unit weights stay at probability 1/2, showing why strict maximality matters. An increasing number of competitors may overwhelm an individual score gap, showing why fixed finiteness matters. Both are explicitly outside the claimed scope.
- Entropy at p=0,1 is zero; the quadratic lower bound becomes 1/2≤log 2. At p=1/2 both deficits vanish. The equivalent z=±1 and z=0 cases are covered.
- At E=0 the entropy budget is nonvacuous: k=0 gives 1≤1 and k≥1 gives 0≤1. E=±1 violates the k=1 budget (2≤1), so exclusion of perfect PR-type bias is an implication of the premise rather than an omitted endpoint. Negative E and odd k are covered by the symmetric bias interval.

## 5. Findings and closeout scope

No FATAL, CRITICAL, or mathematical MAJOR issue was found in the reviewed declarations, their proof dependencies, or the matching derivation/ledger claims. Mathematical status is **PROVABLE AS STATED** within the explicitly fixed finite, positive-support, and conditional operational models. No domain was silently weakened in the load-bearing formal implications.

**Documentation finding D01 — WARN at initial snapshot.** `docs/FORMALIZATION.md` still described the earlier 43-declaration library, said arbitrary sublinear concentration remained outside the code, and listed only the power-bound-to-CHSH portion. Those statements conflict with the current actual sources and with the main-paper formalization table. The root agent acknowledged this and stated that the page is being rewritten from the fresh 170-theorem inventory after the complete build/audit. The current mathematical PASS does not certify stale build/coverage prose. A hash-specific addendum can close D01 after the replacement page is inspected. The older README build statement is historical and must not be presented as verification of the new source snapshot.

The declared limits are intentional and properly propagated: fixed finite supports, fixed scores and priors, positive reference support, no infinite-volume differentiation, no growing-family concentration theorem, no physical derivation of the information-causality budget, and no reconstruction of the full quantum correlation set. Mathematical proof status and physical-premise evidence remain separate.

## 6. Reviewed source hashes

SHA-256 hashes identify the actual local files inspected. A change to a source after this snapshot is not silently covered by this report. The whole main-paper hash may also change for unrelated sections.

| Source relative to repository root | SHA-256 |
|---|---|
| `TongWorld/StatisticalStructure.lean` | `57687c83d81e891201e25375145c22625b94d2e6125e561bdd6f612f76ff48ae` |
| `TongWorld/InformationBounds.lean` | `8c2b09e90b9eba0890494329de176adc232d3d90953449ebb26fd12e7d429fc9` |
| `TongWorld/Variational.lean` | `3d9061b99bf90ba437add96252afb2434c043a98c0268b03eade9a53b1b414ba` |
| `TongWorld/Selection.lean` | `7f19ffb6a210c4a405309a7f7700c67f39f85b7a186702bf2e9fe134c7aaaeae` |
| `TongWorld/Quantum.lean` | `850e80aa7a2351fdfff08b2778bb047014fe27e0be3c8498ccbbb4d496fabee7` |
| `paper/derivations/statistical-structure.tex` | `8e48698be282f941e1a229bb0b2a8e6f166f04961d019e8f6cbce28d470e3783` |
| `paper/derivations/information-bounds.tex` | `b2d3b54917969e637c9b079a5919686e5091405fa9d827065b10f8be4bbf61d1` |
| `paper/PROOF_SKELETON.md` | `14dc6fb67a00e58eac61dcf712e3526260dce7c283c032f83276e8d87e399784` |
| `paper/TongWorld.tex` | `9629545af6d737b1beeaf6fcccd66081461ac735ccd491685605dfcd3c50236f` |
| `docs/FORMALIZATION.md` | `570a5d35057fd6db19c4933e1b3a975afa3bfcaf5ae1a2e5813b034036692699` |
| `docs/theorem-inventory.json` | `19d004f578b2f4b9d75676d4a7facf617098fe92a928d90e77750a180d6b807b` |
| `README.md` | `55add07f8fd7a652720de64ada8c1ef7a2d4d382e3b7b615de949398e331faaf` |

Snapshot recorded at 2026-12-01T14:56:52.753915+00:00 UTC.

## Final documentation closeout — D01 CLOSED

The time/geometry parent reviewer independently read the rewritten `docs/FORMALIZATION.md`, `docs/BUILD_STATUS.md`, and `README.md` after the original semantic review. **D01 is resolved; final review status is PASS with no outstanding finding.** The original warning and original hashes above remain as historical review evidence.

The current coverage page explicitly includes actual moment/log-partition derivatives, variance response, full concentration from arbitrary typewise o(N) remainders, the endpoint-valid binary entropy inequality and entropy-budget-to-CHSH implication, and actual complex Hermitian positivity. Its module counts and finite/continuum scope match the inspected theorem statements. Protocol assumptions and the physical event-cone identification remain explicit external premises/open obligations. The updated build-status page labels the 43-declaration report historical and expressly says it does not certify the expanded source. The README now reports the expanded source's 170-theorem/14-module audit rather than the earlier build.

Independent closeout checks performed against preserved local evidence:

- Ran `python3 scripts/theorem-inventory.py`: `Inventory complete: 170 public theorems in 14 modules`.
- Parsed the full expanded axiom report, including multiline axiom lists and declarations with no axiom dependencies: exactly 170 unique names, exactly equal to the 170 source-inventory names.
- Checked every one of the 14 per-module coverage-table counts against the inventory.
- Checked all 18 entries in `proof-source-hashes.json` against the current local bytes: all match, including the 14 modules, root imports, `Audit.lean`, pinned toolchain and dependency lockfile.
- Checked every axiom reported: the union is exactly `{propext, Classical.choice, Quot.sound}`; there is no `sorryAx` or custom axiom. Some declarations need no axioms.
- Recomputed the complete raw audit SHA-256 and matched the value printed in `BUILD_STATUS.md`.

These checks independently validate documentation alignment, source binding, inventory completeness and the preserved axiom report. They do not assert a newly rerun full remote compilation or a new manuscript layout review; those are the separately recorded root build checks.

Final closeout hashes:

| File | SHA-256 |
|---|---|
| `docs/FORMALIZATION.md` | `9ae110e287bdaaec080b56ee73a8feb3bf85cc30888438d68e3a82d7f0608d9f` |
| `docs/BUILD_STATUS.md` | `f58a587bb37340414882b8c4bc0e30f0f847378bf20b2fe61f9bb05ab037a7a3` |
| `README.md` | `17e5eb7eef4e8b769d747b82ad7954ca4a7adf46f885ac416ea4e6ddb264a7a4` |
| `docs/verification/axioms-expanded-20261201.txt` | `af15a87c5bc26f595c944e2514e11f57ec0750c9ab39cbdff5967d73de872810` |
| `docs/verification/proof-source-hashes.json` | `1f852e1f9eed1434ee95eaaab67f3ed994fc1a8b958ee723ba302c1f3508cc0e` |
| `docs/theorem-inventory.json` | `19d004f578b2f4b9d75676d4a7facf617098fe92a928d90e77750a180d6b807b` |

Closeout recorded at 2026-12-01T14:59:21.000203+00:00.
