# Heat and resolvent review



Verdict: PASS for exact stated scope.



- TongWorld/HeatSaddleAsymptotics.lean — SHA256 eb4019cf25bcd435cbd6aea567989cacdac61a0a47159e1eef8cc334b30f12eb

- TongWorld/MatrixHeatFactorization.lean — SHA256 17f5db177e4f237bdeaed117c0bf4e18d72ec4060a708f4d90eb42b238d5b252



HeatSaddleAsymptotics proves the actual scale ratio limit. Its full minimized-cost theorem assumes a>0, b>0, c>=0, derives saddle positivity/divergence, then uses logarithmic little-o atTop to establish sublinearity. The limiting coefficient is derived algebraically; no saddle asymptotic is assumed.

MatrixHeatFactorization derives matrix exponential factorization from scalar commutation and the actual convergent matrix exponential addition theorem. Its graph resolvent theorem invokes the independently reviewed positive-definite matrix improper-integral theorem after proving graph precision positivity.

No conclusion-as-hypothesis, hidden normalization, sorry, new axiom, or circular proof dependency found.



The saddle theorem concerns the minimizing heatPathCost and its large-distance limit; it does not independently prove that this minimum equals the logarithm of the entire Green-function integral.

The killed heat resolvent is a finite graph matrix statement with alpha>0 and beta>=0; continuum heat kernels, infinite graphs, and ultraviolet limits are not conclusions of this file.



Build exit metadata records: 2. No additional compilation was launched.
