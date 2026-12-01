# Independent review of the expanded continuum derivations

Reviewed on 2026-12-01 by the time/geometry agent, independently of the root agent that wrote the appendix. The task was a mathematical and scope audit; no root manuscript source was edited by this reviewer.

**Final verdict: PASS as a conditional manuscript derivation using its stated analytic inputs.** No incorrect coefficient, sign, determinant power, or remaining blocking mathematical gap was found in the reviewed final source. This is not a claim that the continuum appendix has been formalized in Lean, nor a derivation of its physical premises from observerhood.

Reviewed source: `/Users/stone/projects/tongWorld/paper/derivations/continuum-reconstructions.tex`.

SHA-256: `b3051c044b9c55c3b64a6d6b785fd39012062ab35c7121d0d45ada077507bfa5`.

A byte-identical snapshot is preserved as `expanded-continuum-reviewed-source.tex` in this output directory. Relevant main-paper context was also inspected: the gravity section supplies a smooth compact four-dimensional Riemannian manifold without boundary and a massive scalar operator; the revised free-scalar paragraph explicitly assumes positive mass parameter.

## Corrections raised during this review and resolved

1. The original WKB sentence inferred the Hamilton–Jacobi equation from `A(m²c²−g^{μν}∂μS∂νS)=0` without explicitly excluding `A=0` or specifying leading semiclassical matching. The counterexample is algebraic: if `A=0`, the coefficient vanishes for any phase. The root revised the actual source to a smooth WKB patch with `A≠0`, matching the leading semiclassical coefficient. The main WKB paragraph was updated consistently. Status: **resolved**.
2. The adjacent main-paper formula `exp(−ω_k|ξ|)/(2ω_k)` needs `ω_k>0`; a zero-frequency mode cannot use that expression. The root added `μ>0` to the free-scalar model, which guarantees this for all momenta. Status: **resolved**.
3. The Bessel representation and fixed-order asymptotic were checked against official DLMF identities. The root added a DLMF citation. Status: **resolved**.

## Dependency and hypothesis ledger

| Claim block | Necessary hypotheses / imported input | Assessment |
|---|---|---|
| Gaussian normalization and covariance | Real symmetric positive-definite finite matrix; Lebesgue measure; one-dimensional Gaussian integral | Correct determinant power and covariance. |
| Gaussian maximum entropy | Probability density, finite entropy, finite matching quadratic constraints, fixed precision as their linear combination; relative-entropy inequality | Correct uniqueness almost everywhere. |
| Finite matrix resolvent | Finite orthonormal diagonalization and strictly positive eigenvalues | Correct, with no infinite-sum interchange. |
| Diffusion integral and Bessel form | Fixed `D>0`, `λ>0`, `r>0`, fixed dimension/order; imported Bessel identity | All constants and exponents check. |
| Saddle location/value | Positive reciprocal-scale coefficient and killing rate, nonnegative dimension coefficient | Unique global minimum; asymptotic coefficients check. |
| Lapse elimination | `a≥0`, `b>0`, `e>0`; positive kinetic numerator for attainment | Correct global minimum and zero-tangent infimum boundary. |
| Cone normalization | Positive-definite complex Hermitian 2×2 matrix, positive square root, SL(2,C) congruence invariance, degree-one homogeneity | Correct normalization; continuity is separately required at the boundary. |
| Determinant reverse triangle | Positive-definite first matrix, semidefinite second; continuity for singular first matrix | Correct inequality and equality condition in the stated nonsingular case. |
| Maxwell variation | Smooth fields and compactly supported variations on fixed flat metric; antisymmetry, integration by parts, fundamental lemma | Correct signs and characteristic dispersion. |
| Massive scalar/WKB/nonrelativistic limit | Smooth nonzero-amplitude WKB patch; leading semiclassical order; positive fixed `m,c` for expansion; slow envelope for the approximation | Correct after the clarification above. |
| Orbit stability | `d>2`, positive mass/coupling/radius, actual stationary circular orbit; separately imported transience theorem | Correct radial derivatives and dimension-four degeneracy. |
| Heat-trace curvature term | Closed smooth 4D Riemannian setting from main text, minimally coupled scalar, positive mass or removed zero modes, stated heat expansion and regulator convention | Correct ultraviolet coefficient, sign and regulator dependence. |
| Einstein variation | Stated curvature/stress conventions, fixed boundary treatment, nondegenerate Lorentzian metric, given effective action | Correct cosmological sign and factor `8πG/c⁴`. |

## Detailed mathematical checks

### Gaussian normalization and maximum entropy

Orthogonal diagonalization has Jacobian of absolute value one. Multiplying the one-dimensional integrals gives `(2π)^(n/2) det(A)^(-1/2)`, not a positive determinant power. Completing the square yields the source term `JᵀA⁻¹J/2`; two derivatives of `log Z(A,J)` give covariance `A⁻¹`.

For a competing density with the stated finite matching constraints, `log g_A = −φᵀAφ/2−log Z(A)`. Its cross-entropy is therefore fixed by those constraints. Expanding relative entropy gives exactly `D(q||g_A)=h(g_A)−h(q)`. Strict positivity of `g_A` removes support problems, and equality of densities is correctly asserted only almost everywhere. The positive-definiteness premise is essential: the constant graph mode at zero mass gives a nonintegrable Gaussian on unrestricted Lebesgue space. The text explicitly identifies this case.

### Resolvent, Bessel formula and both logarithmic prefactors

For each positive eigenvalue, the scalar integral is `1/λ_i`; the finite matrix formula follows entrywise. Commutation of the scalar identity matrix with the graph Laplacian justifies the product of exponentials. This does not establish an infinite-volume spectral limit.

For the continuum integral, put `ν=1−d/2`. The integral of `s^(ν−1) exp(−a/s−bs)` is `2(a/b)^(ν/2) K_ν(2√(ab))`. Substitution gives the displayed formula with prefactor `2/(4πD)^(d/2)` and Bessel argument `r√(λ/D)`. This agrees with the official integral representation after a positive change of variable. [DLMF 10.32.10](https://dlmf.nist.gov/10.32.E10)

The large-argument expansion is at fixed order; its leading factor is `√(π/(2z)) exp(−z)`. Combining it with the explicit `r^ν` prefactor gives `−log G = r√(λ/D)+(d−1)log(r)/2+O(1)`. The saddle value instead has the coefficient `d/2`, because it is the negative log integrand rather than the integrated kernel. The distinction is correct. [DLMF 10.40.2](https://dlmf.nist.gov/10.40.E2)

As an exact specialization, dimension three reduces the formula to `exp(−r√(λ/D))/(4πDr)`. Dimension one reduces it to `exp(−r√(λ/D))/(2√(Dλ))`. These checks agree with the known scalar resolvent normalizations, and also follow algebraically from the half-integer Bessel expression.

For the saddle, `I'(s)=(bs²+hs−a)/s²`. Its numerator is strictly increasing on the positive half-line, negative at zero, and eventually positive. This proves the global minimum. Expanding the positive square root gives the stated constant shift `−d/(4λ)` and `O(r⁻¹)` remainder when the other parameters are fixed. At the stationary point, `I(s*)=√(h²+4ab)+h log(s*)`, which directly verifies the displayed large-distance saddle value.

### Lapse and cone boundaries

The lapse square identity is valid because `a/e` and `be` are nonnegative and their product is `ab`. For positive `a`, equality is `a=be²`, with the unique positive solution `√(a/b)`. For `a=0`, every admissible positive lapse has strictly positive cost, while its limit as `e` decreases to zero is zero. The appendix correctly distinguishes infimum from minimum here.

For `A=(det X)^(1/4)X^(−1/2)`, the scalar multiplies a 2×2 matrix, so its contribution to the determinant is squared. Thus `det A=1`, and the congruence gives `√(det X)I`. Group invariance alone would only restrict a function to depend on the determinant; the degree-one homogeneity assumption is needed for the square-root form. Continuity is correctly supplied separately for extension to singular matrices.

In the determinant inequality, subtracting the squared right side gives `(√λ₁−√λ₂)²`, with no missing factor. Equality for positive-definite first matrix is equivalent to `λ₁=λ₂`, hence proportionality. Replacing a singular first matrix by `A+εI` keeps the square roots continuous and gives the full-cone inequality. The passage to general continuous trajectories remains an additional regularity/length-convergence step rather than a claimed Lean theorem.

### Maxwell, Klein–Gordon and orbit signs

In the Maxwell variation, antisymmetry turns the two variations of `F` into the stated single term. Integration by parts changes its sign, yielding `∂μF^{μν}=0`. With the chosen signature, the plane-wave d'Alembertian gives `−ω²/c²+|k|²`; the stated dispersion follows.

Substitution of the WKB ansatz gives the leading coefficient `A(m²c²−g^{μν}∂μS∂νS)`. The final text now limits its inference to a nonzero-amplitude semiclassical patch. For rest-phase removal, the exact intermediate equation is `ψ_tt/c²−2im ψ_t/ℏ−Δψ=0`. Solving for `iℏψ_t` gives the **positive** second-time-derivative term written in the appendix. The energy expansion coefficient of `p⁴` is negative, as stated. Dropping `ψ_tt` is expressly an approximation, not an identity for arbitrary Klein–Gordon states.

Differentiating the centrifugal and attractive power-law terms gives both displayed radial derivatives. The stationary condition implies `L²/m=k(d−2)r₀^(4−d)`. Its substitution gives the factor `(d−2)(4−d)`. At dimension four the two `r⁻²` terms cancel identically under the stationary condition; a strict radial minimum is absent. The imported random-walk transience requirement is kept logically separate.

### Heat trace and Einstein coefficient

For a minimally coupled scalar in the stated boundaryless setting, the coefficient linear in scalar curvature is `R/6`. This is consistent with the general Laplace-type coefficient with endomorphism zero. Boundaries or nonminimal coupling would change the relevant coefficients. [Vassilevich, Eq. (4.27)](https://arxiv.org/html/hep-th/0306138v3#S4.E27)

Multiplication by `−1/2`, the four-dimensional factor `(4πs)⁻²`, and the proper-time measure `ds/s` yields the volume coefficient `−1/(32π²)` and curvature coefficient `−1/(192π²)`. Matching the latter to `−1/(16πG)` gives the stated `Δ(G⁻¹)=I/(12π)`. The split at a fixed small upper scale avoids extrapolating a local asymptotic expansion over the entire integration range. Continuing the counterterm coefficient to infinity is explicitly declared a subtraction convention, with a separately changing finite remainder. Neither a finite measured Newton constant nor a cosmological constant is thereby predicted.

Variation with respect to the inverse metric has `δ√(−g)=−√(−g)g_{μν}δg^{μν}/2`. Consequently the action term `−2Λ` contributes `+Λg_{μν}`. The contracted Palatini term is a divergence under the stated boundary treatment. With the explicitly chosen matter variation, multiplication of the final stationarity equation by `16πG/c³` gives `G_{μν}+Λg_{μν}=(8πG/c⁴)T_{μν}`. Its constants and signs agree with the stated conventions.

## Formalization scope and remaining premises

The appendix explicitly announces manuscript-level analytic derivation, so it does not falsely label Gaussian integration, differential entropy, matrix functional calculus, Bessel asymptotics, differential geometry or Einstein variation as kernel-certified. The new finite companion does verify actual positive graph precision/inverse, the scalar improper resolvent, the global positive-scale minimizations, and finite causal-path inequalities; those results support pieces of this appendix without replacing the imported analytic ingredients.

The remaining physical assumptions include the chosen graph/diffusion limit, Gaussian field and measure, common metric, local event-cone identification, WKB/nonrelativistic regime, force-law/stability criterion, scalar field content, regulator/subtraction scheme, and specified effective gravitational/matter action. Their emergence or dominance in an observer-conditioned primordial ensemble is not proved here. The final appendix states this boundary accurately.

## Final layout-only refresh

After the mathematical review, the author moved the inline orthogonal diagonalization into a display and changed the adjacent sentence to “The change of coordinates preserves Lebesgue measure.” Independent inspection of the complete source diff found this to be the only change. The matrix, positive-eigenvalue hypothesis, coordinate transformation, Gaussian integral, and every later mathematical statement are unchanged. The verdict remains **PASS**.

The earlier semantic-review source had SHA-256 `6f748a62378c20e146527ef5ce8b1014f95e00a69f27b4ce0b979bb7313917e6` and is preserved as `expanded-continuum-reviewed-source-before-layout.tex`. The current byte-identical reviewed snapshot is `expanded-continuum-reviewed-source.tex`, with SHA-256 `b3051c044b9c55c3b64a6d6b785fd39012062ab35c7121d0d45ada077507bfa5`.
