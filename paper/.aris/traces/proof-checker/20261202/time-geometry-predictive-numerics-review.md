# Numerical entropy review

Reviewer: independent time/geometry agent. Result: PASS against the actual frozen source.

The public theorem `predictive_entropy_three_fifths_interval` proves
`1629/20000 < matrixEntropy (binarySignalDensity (3/5)) / Real.log 2 < 1631/20000`.
The endpoints are exactly 0.08145 and 0.08155 bits. The strict interval certifies rounding to 0.0815 at four decimal places.

The quantity is the entropy of the actual explicitly constructed density matrix. I read `binarySignalDensity_actual_entropy`, its equality with the equal mixture of normalized rank-one projectors, and the supporting `matrixEntropy` definition as the real trace of continuous functional calculus of `Real.negMulLog`. The proof does not replace that matrix quantity by an assumed eigenvalue formula. The existing formula is derived through the actual pure-pair matrix identity, spectrum and trace moments, including zero eigenvalues.

The new proof bounds the smaller eigenvalue `q = 1/2 - sqrt(6/25)` between 5051/500000 and 10103/1000000 using the actual square-root square and nonnegativity. It proves 0 < q < 1, so every logarithm and multiplication comparison used for entropy has the necessary sign. Four private inequalities apply mathlib's proved logarithm Taylor remainder, with 12 terms for log(64q) and 3 terms for log(1-q). I inspected the exact mathlib theorem statement and the proved lower/upper bounds for log 2. The use of log(64q) = 6 log 2 + log q reduces the approximation radius without inserting a numerical oracle.

All intermediate and final inequalities are rational arithmetic certificates checked by `norm_num`, `linarith` and `nlinarith`. The lower bound multiplies nonnegative lower bounds for q, -log q, 1-q and -log(1-q); the upper bound uses the corresponding upper bounds with explicit positivity. Division by log 2 uses its proved strict positivity. There is no floating-point assumption, `native_decide`, `sorry`, or additional axiom in this source.

Scope: this is a certificate for the displayed p = 3/5 example and four-decimal rounding. It does not assert an exact decimal entropy or a uniform numerical bound for all p. No semantic defect or hidden conclusion premise found.

Compiler evidence: `20261201T182259.465146Z-29679.json` records a successful pinned `lake build TongWorld.PredictiveEntropyNumerics` with exit code 0. The integrated axiom audit remains the root's separate kernel-dependency check.

## Source hashes

- `TongWorld/PredictiveEntropyNumerics.lean`: `cafe0ea4cb9d6d62ab7f66809c95d04d99b9dde5be6d9679ec2f1d24854adf67`
- `TongWorld/PredictiveEntropy.lean`: `6c26d2cb3346fd112f8f30215a8d8e6a7c03d2b53eff7da47713c6274ed3ab08`
- `TongWorld/PureStateEntropy.lean`: `e7284062c8d5ffad736a7c9c51eafeb7652f72382e054b467cdc5c297f55ee0f`
- `TongWorld/QuantumStructure.lean`: `02fadcb5cd1ca5f00a6406c982ffe1d399197d789bd117679060bfb0f1a4d1e9`
