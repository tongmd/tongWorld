# Independent actual-source review: RankApproximation

Reviewer: `/root/tongworld_time_geometry`. Read the complete actual source, including kernel-projection lower bound, threshold construction, no-tie rank equality, spectral-theorem existence, and matrix-coordinate bridges.

PASS for the stated finite-dimensional real Hilbert-space and real-matrix scope. The lower bound is against every competing linear map B, not merely spectral truncations: projection to ker(B) annihilates B, Hilbert–Schmidt contraction controls the projected error, Parseval identifies the spectral weighted projection norms, and rank–nullity turns their sum into the actual range rank. Each projection weight lies in [0,1], giving the scalar min bound without a hidden best-approximation premise.

The constructed truncation achieves that lower bound. Its rank is independently proved equal to the cardinality of selected strictly positive Gram eigenvalues. For arbitrary optimizers away from threshold ties, the proof shows a sum of nonnegative scalar deficits is zero; strict gaps force each kernel-projection weight to be exactly 0 or 1. The trace/rank identity then establishes the same selected rank for every optimizer. This equality argument does not assume the competitor commutes with the Gram operator.

The unconditional existence theorem obtains the Gram eigenbasis from mathlib's finite-dimensional spectral theorem. The squared-error bridge is the ordinary sum of squared matrix entries and the rank bridge is actual Matrix.rank. No complex-matrix extension, uniqueness of the optimizing map, or classification of all tied optimizers is asserted by these statements. Threshold tie freedom is compatible with the results but not separately classified here.

Source SHA-256: `faf8105d9934a4ff53ab3def8bdc8b6c93e78b9899036bef90319b99a6e26597`. Review is semantic actual-source review; final compiler/audit status is tracked separately by the parent.

## Final source closeout

Re-read the final matrix-coordinate bridge and the newly added zero-penalty uniqueness argument. Both pass: basis-vector vanishing follows from a zero sum of nonnegative squared norms, basis extensionality gives the zero linear map, and comparison against T forces every zero-penalty optimizer to equal T. The previous projection and no-tie rank analysis is unchanged. Parent reports the pinned final build passed. Current source SHA-256: `44d8028acc7904e84ae19a830966d4bd868a649806a6b32d9aba5eeb795aceb9`.
