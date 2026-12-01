# Independent review: continuum resolvent

**PASS** at SHA-256 `1c37520f870e20d01ddb4bea99c1a27759abdeb76939b3f03359b1b4b7dc05d3`. Reviewer: `continuum_full`. The final source and complete differential/integral chain were read.

Compiler metadata `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T184453.271168Z-42431.json` records exit 0 for the exact proof bodies. Two documentation comments were added afterward; the root-coordinated integrated replay will bind the final complete source. This review does not claim a separate reviewer compiler run.

- Actual finite-dimensional Gaussian integration fixes the spatial heat-kernel normalization, integrability and Fourier transform. The transform convention is exp(-2 pi i inner(x,w)), giving exp(-4 pi² D s norm(w)²).
- Positivity, spatial mass one, and the convergent killing exponential prove integrability on actual time-space product measure. The unit-modulus Fourier character preserves the integrable majorant, justifying the Fubini swap rather than assuming the multiplier.
- The same radial heat integral as GreenFunction is identified with the actual L1 spatial Green representative. Its Fourier transform is the reciprocal mu+4 pi² D norm(w)². Convolution is an actual Lebesgue integral and its Fourier identity is proved for actual integrable functions.
- The differential operator uses an actual finite sum of iterated Frechet directional derivatives along an orthonormal basis. Fourier differentiation and the basis norm identity derive its elliptic symbol.
- For every Schwartz f, the actual convolution G*(A f) is continuous and integrable, with integrable Fourier transform equal to Fourier(f). Actual Fourier inversion yields pointwise G*(A f)=f.
- Global Schwartz derivative seminorms give integrable bounds C norm(G(y)) for the actual convolution derivatives. Parametric differentiation yields first directional derivatives; applying the same result to Schwartz directional derivatives yields the actual second derivatives. Integral linearity then proves A(G*f)=G*(A f)=f pointwise.
- The final source explicitly identifies the Bochner-selected almost-everywhere representative and does not assume time-integral convergence at the origin. The left-inverse terminology for G*A was corrected before the final review; a separate final theorem establishes A*G.

## Exact scope

- D>0 and mu>0 are explicit. No massless zero-frequency inverse is asserted.
- The time integral may fail to converge at exceptional spatial points; the L1 representative is used consistently by the Fourier and convolution theorems.
- The inverse identities hold for every Schwartz source in any finite-dimensional real inner-product space, rather than only compactly supported sources.
- Actual pointwise inversion uses continuity and integrable Fourier transforms, so an almost-everywhere Fourier injectivity statement is not silently upgraded.
- The theorem does not assert a maximal unbounded L2 operator domain; the two-sided test-function resolvent is exactly the scope used for the main kernel expression.

No semantic repair is requested. This closes M01 in the earlier scope-ledger review.

The final integrated normal module build has now passed at the exact frozen source hash. Metadata: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T184651.394481Z-43159.json` (exit 0). The JSON companion binds this metadata and verifies that the reviewed and integrated source hashes agree.
