# Plane wave review

Independent actual-source review: PASS.

Source: `TongWorld/PlaneWaveDispersion.lean`

SHA256: `9d611b621f2c95c26cdf7aa1be29a20c9a99373ce1101243c4b4a91ed7901bd2`

The phase derivative is the actual continuous linear map of coordinate projections; second coordinate derivatives are derived by Fréchet chain rule.

The wave operator is evaluated on the actual cosine field. Necessity of nullity evaluates at the origin and cancels the explicitly nonzero amplitude.

Transversality derives the Lorenz gauge identity. Maxwell residual is then related to the actual wave operator through the previously proved gauge theorem, with a nonzero polarization component ensuring necessity.

The Minkowski corollaries explicitly assume c != 0, use time coefficient 1/c^2 and phase -omega*t+k*x, and derive omega^2=c^2 sum k_i^2.

Constant diagonal inverse metric and ideal cosine plane modes.

No finite-speed support propagation theorem for general Cauchy data is asserted.

No conclusion is assumed as an input hypothesis.
