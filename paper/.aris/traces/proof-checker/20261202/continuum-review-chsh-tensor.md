# Independent review: CHSH and tensor entropy

Verdict: **PASS** for the stated finite-dimensional constructions. Reviewer: `continuum_full`.

The reviewer read all three source files and the actual CFC entropy and effect-form definitions. The successful compiler evidence is the frozen-source owner build recorded below; this review does not claim a second compiler invocation.

| Source | SHA-256 |
|---|---|
| `TongWorld/CHSHRealization.lean` | `dc4fa5f1a060f86b48efff7fc225de5a1b5e64af74933dea5690799e407c3b1f` |
| `TongWorld/TensorEntropy.lean` | `ce7efb7c3cef2052aa9941d07c00f64200dc114c834c196c3918a0e586aa39fe` |
| `TongWorld/TensorPowers.lean` | `bd68f11f9a721ed17d34a16f4772f47dd22fce621a33f736f4612fb2530bc0e7` |

Compiler metadata: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T181649.923789Z-27148.json` (exit 0). The adjacent log replays the tensor modules and finishes `CHSHRealization` successfully. The JSON companion binds both evidence files to their hashes.

Explicit Alice Z/X and Bob r(Z±X) -> Hermitian involutions and PSD projective effects -> normalized Bell vector -> complete tensor Born joint law equal to boxLaw r -> uniform marginals and exact success -> positive r=1/sqrt(2) gives CHSH=2sqrt(2).

Three uniformly shared Boolean bits define eight deterministic strategies. Alice uses only x and shared bits; Bob uses only y and shared bits. Their actual joint law equals boxLaw(1/2), attaining success 3/4.

Actual unitary diagonal star-algebra homomorphism and continuous functional-calculus naturality -> explicit Kronecker diagonalization preserving the full indexed eigenvalue multiplicities -> trace-weighted entropy identity -> ordinary entropy additivity for PSD trace-one matrices.

Actual recursive tensor carrier and matrix -> PSD and trace-one properties for each finite power -> S(rho tensor-power k)=k S(rho), including k=0.

## Boundary cases

- Zero eigenvalues and pure states use the continuous negMulLog zero convention, so singular density matrices are covered.
- The zero-copy carrier is PUnit and its identity matrix has entropy zero; k=0 is proved explicitly.
- Spectral multiplicities are retained by the indexed diagonal even though the auxiliary spectrum theorem is set-valued.
- Unnormalized Hermitian inputs obey the weighted trace formula, rather than incorrectly assuming ordinary entropy additivity.
- Both signs of r satisfy generic r-squared lemmas; the final attainment theorem chooses positive 1/sqrt(2).
- The local model contains no dependence on the other party's actual input.

## Exact scope

- CHSHRealization proves explicit classical and quantum attainment, not an arbitrary-observable Tsirelson upper bound. The separate recursive-channel theorem proves the upper bound in its declared isotropic family under information causality.
- Tensor entropy concerns actual finite-dimensional density matrices and arbitrary finite tensor powers. An asymptotic operational coding theorem is a separate statement.
- No conclusion-as-hypothesis, unproved custom axiom, or surrogate scalar entropy quantity was found in these source chains.

No semantic repair is requested.
