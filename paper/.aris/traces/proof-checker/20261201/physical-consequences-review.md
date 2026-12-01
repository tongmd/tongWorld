# Independent source review: finite physical consequences

Review date: 2026-12-01 (Asia/Shanghai).

Status: **PASS for the declared finite mathematical results and their stated prose consequences; broader physical claims remain model-dependent/imported as itemized below.** No mathematical error or unsupported identification between the inspected formal statements and their matching derivation statements was found. This is a fresh mathematical and semantic audit; it is not an independent derivation of the physical premises.

Declared sources:

- `/Users/stone/projects/tongWorld/TongWorld/PhysicalConsequences.lean`
- `/Users/stone/projects/tongWorld/paper/derivations/physical-consequences.tex`

Final SHA-256 digests, independently computed after the final-source signal:

| Artifact | SHA-256 |
|---|---|
| `TongWorld/PhysicalConsequences.lean` | `7790c039f826ae7457bec19673b15e86111c575a125a740e89ac816fff5ddc24` |
| `paper/derivations/physical-consequences.tex` | `534f4462ad5a7150e707e23d94944a3c88e5f5566d81eadfeab88bb79899a391` |
| `output/tongworld-physical-consequences-20261201/build-and-axioms.log` | `dfb2b145b310cfe84e6b6f314a5bdf9eecc4ca7f78c85970fbaf1f7d792d535a` |

Context read, outside the declared closure: the detector, Jacobi, graph-Gaussian, and heat-kernel application paragraphs of `paper/TongWorld.tex`. No repository file was edited. The proof-checker and proof-writer instructions were read; audit-only scope overrides their default artifact destinations. RecallOS global and research rules were recalled.

## Method and evidence boundary

I read every definition, theorem statement, and proof in the initial Lean source, then separately read the entire added consensus block and the complete final TeX derivation. I checked the formulas algebraically, matched domains and hypotheses, traced the dependency graph, and tried explicit degenerate and excluded cases. The final file contains no `sorry`, `admit`, `axiom`, `unsafe`, or similar local escape declaration.

I inspected `build-and-axioms.log`: it records `Built TongWorld.PhysicalConsequences`, `Build completed successfully`, and an axiom report for each of the 14 public results. Every report lists exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or custom axiom appears. The project pins Lean 4.19.0 and mathlib v4.19.0. This checkout has no local `.lake` dependency directory; the author ran the build remotely. I independently queried that remote source using `sha256sum` over SSH and confirmed its digest exactly matches the local final Lean digest above. I did not repeat an already successful compiler run. The evidence is therefore an independently inspected build/axiom log plus matching local and remote source hashes, alongside this independent semantic review, rather than a second compiler invocation.

## Exact formal claim ledger and dependency skeleton

| Named result | Exact domain and hypotheses | What its conclusion establishes | Main dependencies |
|---|---|---|---|
| `TongWorld.clock_calibration_iff_trivial_holonomy` | Any vertex type; an undirected `SimpleGraph`; connectedness, including nonemptiness; strictly positive oriented-edge ratios | Every finite closed walk has product one iff positive vertex units give `r u v = s v / s u` on edges | Recursive walk product, append multiplication, positivity, telescoping, connected reachability |
| `TongWorld.graph_precision_and_inverse_positive` | Finite unweighted simple graph; real `α > 0`, `β ≥ 0` | The actual matrix `α I + β L_G` and its inverse are positive definite; determinant is positive | Mathlib Laplacian positive semidefiniteness; diagonal positive definiteness; addition, inverse, determinant theorems |
| `TongWorld.connected_graph_zero_energy` | Finite connected simple graph; arbitrary real vector | Laplacian quadratic energy is zero iff every pair of vertex values is equal | Mathlib zero-energy iff equality along reachable vertices; connectedness |
| `TongWorld.positive_mode_resolvent` | Real scalar `a > 0` | Integrability on `(0,∞)` and Lebesgue integral `∫ exp(-a s) ds = a⁻¹` | Mathlib integrability and integral of a decaying exponential on a half-line |
| `TongWorld.positive_lapse_bound` | Real `a ≥ 0`, `b > 0`, `e > 0` | Global lower bound `a/e + be ≥ 2√(ab)`, with equality iff `a = be²` | Difference of squares and nonnegative square root |
| `TongWorld.positive_lapse_minimizer` | Real `a > 0`, `b > 0` | `e = √(a/b)` is positive, attains the lower bound, and minimizes over every positive lapse | Previous bound and `sqrt` square identity |
| `TongWorld.spectralSubsetCost_eq_residual` | Finite index type, arbitrary real weights and penalty, arbitrary retained subset | Defined per-mode objective equals discarded weight sum plus `η × cardinality` | Finite sum partition |
| `TongWorld.spectral_subset_threshold` | Same finite domain; arbitrary real weights and penalty | The strict-threshold subset minimizes globally; equality holds exactly when all above-threshold modes are included and all below-threshold modes excluded | Pointwise minimum comparison; strict finite-sum comparison; tie case analysis |
| `TongWorld.heat_saddle_unique_minimum` | Real `a > 0`, `b > 0`, `c ≥ 0` | Displayed positive saddle is the unique global minimizer over the entire positive half-line | Saddle quadratic equation; exact cost gap; `log y ≤ y−1`; strictly positive square term away from the saddle |
| `TongWorld.consensus_conservation_and_dissipation` | Finite index type; fixed real symmetric nonnegative weights; a function `c : ℝ → I → ℝ` whose coordinate derivatives satisfy the actual consensus ODE at every real parameter | The total `Σᵢ cᵢ` agrees at every pair of parameters, and the squared norm `Σᵢ cᵢ²` is antitone on `ℝ` | Finite-sum cancellation, exact symmetrized derivative identity, derivative-zero constancy, nonpositive-derivative monotonicity |
| `TongWorld.FiniteClock.detector_integral` | Natural `m > 0`, natural `n ≥ 0`, real `0 < q ≤ 1` | Actual PMF-measure expectation of the defined estimator is `n` | Explicit product weights, normalization, moment recurrence, PMF integral-to-finite-sum identification |
| `TongWorld.FiniteClock.detector_variance` | Same | Actual Mathlib variance is `n(1−q)/(mq)` | Explicit second moment recurrence, centered-square expansion, scaling, measure-variance identification |
| `TongWorld.FiniteClock.detector_relative_rms` | Previous assumptions plus `n > 0` | Square root of the actual expected squared fractional error equals `√((1−q)/(mnq))` | Unbiasedness, variance, division by nonzero `n` |
| `TongWorld.FiniteClock.detector_fractional_chebyshev` | Previous assumptions plus `ε > 0` | The actual PMF measure of fractional error at least `ε` is at most `ENNReal.ofReal((1−q)/(mnq ε²))` | Finite-space square integrability; Mathlib Chebyshev; positive-threshold event equivalence |

All arrows are one-directional dependencies among earlier definitions/lemmas or imported Mathlib facts. I found no circular argument. The Bernoulli expectation and variance are not assumptions: the recursive product probability and both moment recurrences are explicit.

## Prose consequences versus separately named kernel results

The following are mathematically valid immediate consequences or supplied hand arguments, but the final file does not contain a separate public theorem with exactly that conclusion:

- Reciprocal ratios follow from a two-edge out-and-back closed walk. The calibration theorem includes all closed walks, so this is covered by its hypothesis; it is not silently assumed in the construction. Independence of path multiplication and freedom to rescale all vertex units follow as well.
- The general componentwise zero-energy statement is an imported Mathlib theorem used by the named connected-graph specialization; the public local theorem states only the connected case.
- The precision quadratic-form expansion, the nonnegativity sum-of-squared-edge-differences representation, and scalar positivity of precision eigenvalues follow from the actual Laplacian/positive-definite matrix facts. The local theorem is a matrix positivity theorem, not a Gaussian-normalization theorem.
- `positive_lapse_minimizer` does not itself state uniqueness. Uniqueness follows from `positive_lapse_bound`'s equality characterization: if two positive minimizers satisfy `a = be²`, then their positive squares agree. For `a = 0`, strict positivity `be > 0` prevents attainment; the sequence `e_k = 1/k` (positive integer `k`) gives costs `b/k → 0`, proving the claimed infimum. The limiting sequence is not separately formalized.
- The spectral minimum value `Σᵢ min(wᵢ,η)` is the value of the exhibited threshold subset, by evaluating each summand. The named theorem states optimality and the complete equality classification, rather than that minimum-value formula verbatim.
- The heat-saddle expression after substituting `a = r²/(4D)`, `b = λ`, `c = d/2` is an algebraic consequence, with the required `r > 0`, `D > 0`, `λ > 0`, `d ≥ 0` explicitly present in the derivation text. No derivative theorem is needed for the global minimization proof.
- Consensus mean conservation follows from total conservation when the finite index type is nonempty. The squared-norm derivative identity is actually proved inside the theorem, but not separately exported. Vanishing dissipation implies equality across every strictly positive-weight edge because each summand is nonnegative; connectivity of the positive-weight support then forces a constant state. This last weighted zero-dissipation characterization is a correct prose consequence and is not the unweighted `connected_graph_zero_energy` theorem applied without modification. No existence theorem for ODE solutions or convergence-rate theorem is asserted by the public consensus result.
- The TeX grid space `{0,1}^{m×n}` and Lean's recursively nested `Trials (m*n)` are related by listing the coordinates. This elementary reindexing is explained in the TeX proof but is not a separately implemented equivalence. The Lean product law itself is genuine: `weight` recursively multiplies `q` or `1−q`, normalization is derived, and `pmf` is a Mathlib PMF. The result is not just an uninterpreted custom sum called a probability.
- The Chebyshev conclusion is encoded in extended nonnegative reals. Since the stated real bound is finite and nonnegative under the hypotheses, it is the same ordinary probability bound displayed in TeX. Bounds larger than one are valid but may be uninformative.

## Counterexample and boundary pass

These are algebraically checked probes, not numerical suggestions. No probe refutes a declared theorem under its hypotheses.

1. **Calibration requires all closed walks.** On a two-vertex single-edge graph, take both oriented ratios to be `2`. There are no simple cycles, but the out-and-back walk has product `4`; no positive vertex potential can realize both ratios. The actual theorem and TeX explicitly include that walk, so they exclude this false weaker premise. Infinite connected graphs remain allowed because each chosen walk is finite. The one-vertex graph is valid with arbitrary positive unit; no nontrivial edge constraint arises.
2. **Connected zero modes versus disconnected graphs.** On two isolated vertices, `L = 0` and `x = (0,1)` has zero energy without being globally constant. The named zero-mode theorem requires connectedness. The positive-precision theorem does not: it reduces here to `α I`, which is positive definite for `α > 0`.
3. **Mass and smoothness signs matter.** With `α = 0` on a nonempty graph, constant vectors lie in the Laplacian kernel, so the precision generally is not invertible. On one edge, `L` has eigenvalues `0,2`; `α = 1`, `β = −1` gives eigenvalues `1,−1`. Both cases are excluded. `β = 0` is included and works. A zero-vertex graph has determinant one and vacuous positive definiteness, so it creates no contradiction with the formal statement.
4. **Scalar resolvent at the boundary.** For `a = 0`, the integrand is one and is not integrable on the half-line; for `a < 0`, it grows exponentially. Strict positivity is present.
5. **Lapse degeneracy.** At `a = 0`, `b = 1`, every admissible value is `e > 0`, so the minimum zero is unattained. At `a = b = 1`, the only equality point is `e = 1`. Dropping `b > 0` or allowing negative/zero lapse would invalidate the intended conclusion; both exclusions are explicit.
6. **Spectral ties and zero penalty.** With weights `(0,1,1,2)` and `η = 1`, every minimizer excludes the first mode, includes the last, and freely selects either tied middle mode. With `η = 0`, every positive-weight mode is included and zero-weight modes are optional. The empty index set has a zero objective and the vacuous characterization. Negative real weights/penalties also satisfy the Lean scalar theorem, making its scope stronger than the nonnegative physical specialization rather than weaker.
7. **Heat saddle edge cases.** At `c = 0`, the formula reduces to `√(a/b)` and the gap is `b(x−s*)²/x`, preserving uniqueness. At `a = 0`, `b > 0`, `c = 0`, the cost has only an unattained infimum as `s ↓ 0`; for `c > 0`, it tends to `−∞` there. The strict `a > 0` / `r > 0` assumption correctly excludes both. The display is not valid as a formula for `b = 0`; that boundary is also excluded.
8. **Detector boundaries.** At `n = 0`, the sample space has one empty outcome, its weight is one, and estimator, expectation, and variance are zero. Relative-error claims require `n > 0`. At `q = 1`, the PMF is concentrated on the all-success sequence, and the claimed variance, RMS, and positive-error probability are zero. `m = 0`, `q = 0`, and `ε = 0` are correctly excluded wherever division or a positive Chebyshev threshold is required.
9. **Independence is substantive.** If every detector shares exactly the same Bernoulli history, then `K₁ = ⋯ = K_m = K` and `Var(K/q) = n(1−q)/q`, without the factor `1/m`. This is not a counterexample to the theorem, because the explicit product law rules it out. Independence cannot be exported as a derived property of real detector physics.
10. **Consensus signs, symmetry, and connectivity.** Empty `I` gives zero sums and vacuous conservation/dissipation; the TeX appropriately requires nonemptiness only for the mean. All-zero weights allow unequal constant coordinates, with zero dissipation; positive-weight connectivity is therefore essential for consensus of states, and the text states it. If a two-node edge has symmetric weight `−1`, then `c(t) = (exp(2t), −exp(2t))` solves the resulting ODE while its energy `2 exp(4t)` increases, illustrating why nonnegative weights are required. If `w₁₂ = 1` and `w₂₁ = 0`, then `c(t) = (exp(−t), 0)` solves the directed ODE but its total is not conserved, illustrating why symmetry is required. These are excluded cases, not counterexamples. Counting both ordered edges produces exactly `E′ = −Σᵢⱼ wᵢⱼ(cᵢ−cⱼ)²`; no factor of two is missing.

## Imported, model-dependent, and unformalized scope

The sources correctly separate the following from the named finite formal results:

- Eckart–Young/SVD matrix approximation is the bridge from a matrix rank problem to the scalar subset objective. The scalar tie theorem does not classify every matrix minimizer under rotations within degenerate singular-value subspaces.
- Finite spectral-theorem/functional-calculus assembly of the matrix resolvent is a short correct further argument: an orthogonal diagonalization gives each entry as a finite linear combination of integrable scalar exponentials, allowing integration term by term. No infinite exchange is required. It is not implemented in this local theorem.
- Gaussian normalization, identification of covariance with inverse precision, and maximum differential entropy under feasible moment constraints require probability-density results beyond positive definiteness. The source explicitly marks that distinction.
- A diffusion limit requires a specified sequence of graphs/scalings and a convergence mode. An infinite-dimensional Green operator, continuum heat kernel, and reconstructed quantum field are not consequences of the scalar integral alone.
- A global minimizer of the negative-log integrand does not establish a controlled Laplace/saddle approximation to the integral. The parameter regime, remainder, and uniformity of any large-distance asymptotic remain separate. No such estimate is proved here.
- Jacobi substitution requires a positive kinetic metric and `E > V` on the relevant path; diffusion substitution requires `D > 0` and `λ(q) > 0`. Pointwise scalar elimination alone is not a theorem about existence/regularity of minimizing paths or interchange of an integral and an infimum over a constrained function space. With an unconstrained positive lapse and sufficient regularity, the displayed pointwise reduced integrand is valid; at zero tangents it is an infimum statement as explicitly noted.
- Calibration ratios describe compatible local units, not equality of metric durations accumulated along different spacetime paths. The prose explicitly preserves this distinction.
- The Bernoulli detector model specifies fixed counts and known common detection probability. It does not establish independence, stationarity, calibration knowledge, a continuous physical time limit, or a general quantum-clock accuracy theorem.
- The consensus theorem is conditional on an actual global differentiable solution and fixed symmetric nonnegative weights. It does not construct that solution, establish a spectral gap, show exponential convergence, or prove that the auxiliary parameter is physical time. Candidate field-speed positivity is not assumed or proved in the formal theorem, whose coordinate domain is all real values.

## Findings and closure

No open invalidity, missing hypothesis, illicit infinite interchange, circular dependency, or formal/prose mismatch was found in the final declared source pair. The distinctions above are scope records, not requests to weaken the correctly scoped finite theorems. There are no FATAL, CRITICAL, MAJOR, or MINOR mathematical findings requiring a source repair in this declared audit scope.

The final-source signal was received; the added consensus result, final derivation text, complete 14-result axiom log, and matching local/remote source digest have been inspected. All declared finite statements are **PROVABLE AS STATED**, with the named Lean theorems kernel-checked according to the inspected build evidence. The exact source pair above passes this audit. This verdict does not extend to the continuum, Gaussian, matrix-approximation, reconstructed-physics, or asymptotic claims explicitly placed outside these formal results.
