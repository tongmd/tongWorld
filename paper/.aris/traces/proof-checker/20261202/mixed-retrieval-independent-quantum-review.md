# Mixed retrieval review

Independent actual-source semantic review: PASS. Pinned direct Lean check and normal primary build: PASS, exit 0.

Source: `TongWorld/MixedRetrieval.lean`

SHA256: `ee8078f3b4c88f9d014e52cecddf4513de509961ba47e71d4fd7cb78fdd3c0e9`

Compiler metadata: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T182108.507619Z-29183.json`

Re-read frozen final source, including explicit positive-weight cancellation and the correct-outcome single surviving finite sum. Semantic PASS.

The trace identity expands the actual Hermitian spectral decomposition, retaining the eigenvector quadratic forms and real eigenvalues.

Trace one yields an actually positive eigenvalue. One corresponding unit eigenvector is selected before universal quantification over effects. For any PSD effect, nonnegative spectral summands force its quadratic form to vanish on this selected component whenever the density trace outcome is zero.

Each encoded word receives a fixed selected eigenvector. Every wrong-bit outcome is zero; completeness of each bit-dependent binary POVM then makes the correct outcome one.

The existing exact pure-state retrieval theorem applies to those same bit-dependent effects and yields 2^n <= dim. No common full-word POVM, full-rank density, or strictly positive spectrum is assumed.

Finite-dimensional arbitrary PSD trace-one density matrices; exact zero-error retrieval of every input word and every selected bit.

The result is a one-shot Hilbert-dimension lower bound; it does not assert approximate-retrieval or asymptotic compression bounds.

Normal build metadata: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T182238.065756Z-29551.json`
