# Independent final source review: complex Hermitian positive cone

Reviewed on 2026-12-01 by the time/geometry agent, independently of the author of `HermitianCone.lean`. This is a mathematical and claim-scope review of actual final source. No source was edited by this reviewer.

**Verdict: PASS.** The load-bearing statements concern actual `Matrix.PosSemidef` for complex matrices; no conclusion is inserted as a postulated eigenvalue premise. Singular matrices, zero matrices, and the future orientation are handled. No mathematical defect or inflated scope was found in the new appendix or P35 ledger entry. The old `docs/FORMALIZATION.md` is awaiting root closeout synchronization and currently understates the expanded coverage.

## Source binding

- `TongWorld/HermitianCone.lean`: `104099c2c2fb7fc93a0fa58d3958747a8bb14c18a77bb13784a13c895e04f5be`
- `paper/derivations/hermitian-cone.tex`: `6a8fec5d84b196b2ba4b1f93c50fc56dcfec2b6b65d9995c95d8f6fedeb06604`
- `paper/PROOF_SKELETON.md`: `14dc6fb67a00e58eac61dcf712e3526260dce7c283c032f83276e8d87e399784`
- `paper/TongWorld.tex`: `9629545af6d737b1beeaf6fcccd66081461ac735ccd491685605dfcd3c50236f`

Byte-identical Lean and appendix snapshots are preserved as `final-hermitian-cone-reviewed-source.lean` and `final-hermitian-cone-reviewed-source.tex`. This review does not substitute for the full compiler/axiom audit being run by the root agent and does not claim a separate compiler run.

## Load-bearing proof checks

1. **Actual positive-semidefinite criterion.** `hermitianTwo_posSemidef_iff` proves `M(a,d,c).PosSemidef ↔ 0≤a ∧ 0≤d ∧ normSq(c)≤a*d`. Necessity evaluates the genuine quadratic form on both coordinate vectors and uses mathlib's positive-semidefinite Gram factorization to obtain a nonnegative determinant. Sufficiency proves Hermiticity and nonnegative quadratic form directly. For `a>0`, its exact square-completion identity gives `a*Re(z*Mz)=|a*u+c*v|²+(ad−|c|²)|v|²`. For `a=0`, the determinant inequality forces `c=0`, and the remaining form is `d|v|²`. The proof separately establishes zero imaginary part, so positivity is not only positivity of a selected real expression.
2. **Exact Pauli-coordinate cone.** `pauliCoordinate_det` is the actual complex determinant equal to the real cast of `t²−x²−y²−z²`. `pauliCoordinate_posSemidef_iff` proves precisely `sqrt(x²+y²+z²)≤t`. The forward proof derives `t≥0` from both diagonal inequalities before using the squared determinant bound. The reverse proof derives `|z|≤sqrt(x²+y²+z²)` and both diagonal inequalities. Consequently this is the future cone, rather than a determinant-only double cone.
3. **Complex congruences.** `specialLinear_congruence_det` assumes `det A=1` and uses determinant multiplicativity and conjugate transpose. Positivity is preserved by any complex congruence `A X A†`. The reverse implication in `specialLinear_congruence_posSemidef_iff` uses an actual inverse justified by the unit determinant. The inverse cancellation is on the correct sides: `A⁻¹A=I` and `A†(A⁻¹)†=I`.
4. **Every Hermitian matrix and uniqueness.** `hermitian_has_pauli_coordinates` derives real diagonal entries and conjugate off-diagonal entries from actual `M.IsHermitian`. It constructs `t=(Re M00+Re M11)/2`, `z=(Re M00−Re M11)/2`, `x=Re M01`, `y=−Im M01`, which matches the convention `x−iy`. `pauli_coordinates_unique` recovers these coordinates from matrix equality. This supplies actual existence and injectivity, not merely a four-parameter example.
5. **Generality and dependencies.** `complex_posSemidef_det_nonneg` applies to every finite complex matrix and invokes mathlib's Gram factorization; no spectral decomposition is supplied as an unproved user axiom. The specific cone statements concern finite 2×2 matrices. Their use of real arithmetic and square roots is consistent with the pinned mathlib APIs.

## Boundary and attempted-counterexample checks

- `diag(0,1)` satisfies the criterion and is singular positive semidefinite. The `a=0` branch does not divide by zero.
- `a=0,c≠0` cannot satisfy `|c|²≤ad`; this blocks a spurious boundary case.
- `diag(−1,−1)` has positive determinant but fails the diagonal inequalities. Likewise Pauli coordinates `(−1,0,0,0)` have positive determinant but fail the future-cone inequality. The actual proofs exclude both.
- `(t,x,y,z)=(1,1,0,0)` gives `[[1,1],[1,1]]`, a null nonzero positive-semidefinite matrix; equality at the cone boundary is included. The origin is included too.
- `A=0` sends any matrix to zero, so the reverse congruence claim would be false without invertibility. The stated unit-determinant hypothesis excludes this counterexample.
- An upper-right entry `2+3i` requires `(x,y)=(2,−3)` under the source's convention; the coordinate construction uses exactly that sign.

## Claim and hypothesis ledger

| Claim | Actual formal scope | Separate obligation |
|---|---|---|
| Hermitian coordinates | Existence and uniqueness for every complex Hermitian 2×2 matrix | No physical interpretation supplied |
| Determinant | Exact 3+1 quadratic form in the four real coordinates | Identification with spacetime interval |
| Cone | Actual positive semidefiniteness iff future-cone inequality, including boundary | Event displacements are this cone |
| Congruence | Full complex determinant-one matrices preserve determinant and PSD in both directions | Classification as a double cover of the proper orthochronous Lorentz group |
| Invariant duration | Manuscript normalization under SL(2,C) invariance, degree-one homogeneity, and boundary continuity | Not claimed as a theorem in this module |
| Matrix determinant reverse triangle | Manuscript derivation using finite spectral normalization and continuity | Not claimed as a theorem in this module |

The new `paper/derivations/hermitian-cone.tex` explicitly distinguishes the formal matrix results from group-cover classification and invariant-clock choice. `paper/PROOF_SKELETON.md` P35 correctly labels normalization/reverse triangle as DERIVED and physical event-cone identification as OPEN. The main coverage-table phrase “full complex Hermitian positive cone” is supported by the actual criterion and coordinate-surjectivity theorem. It does not say the Lorentz-group double-cover classification has been formalized.

## Coverage-documentation closeout

The pending documentation synchronization mentioned above is complete. The parent reviewer read the final coverage/build/README sources and independently verified the source inventory, raw axiom report and recorded hashes. D01 is CLOSED; see `final-documentation-closeout.md` for the exact document hashes and evidence. The mathematical verdict remains PASS.
