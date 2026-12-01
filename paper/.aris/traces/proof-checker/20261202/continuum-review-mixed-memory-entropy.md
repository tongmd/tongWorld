# Independent review: exact mixed-memory entropy

**PASS** at SHA-256 `56601b7abc6cb247926c450fc3f22ec6166fa01699e3a2e6e22bbf98bc1ce878`. Reviewer: `continuum_full`.

The full external source `/Users/stone/output/tongworld-full-lean-20261201/MixedMemoryEntropy.lean` was read. The successful pinned compiler metadata `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T183243.765506Z-37117.json` records exit 0. No separate reviewer compiler invocation is claimed.

- Actual positive spectral components of each input density inherit all exact bit outcomes because every wrong-outcome summand is nonnegative and the total is zero. The complementary correct-outcome probability follows from the actual normalized POVM and unit spectral vectors.
- Distinct bit words differ at some bit. The existing actual POVM overlap bound forces every cross-word positive spectral vector overlap to zero. Expanding the original density matrices as weighted spectral dyads then proves rho_x rho_y=0; this does not replace them with selected pure encodings.
- Each PSD trace-one density has eigenvalues in [0,1], hence rho_x-rho_x² is PSD. Cross products vanish, so the actual sum S satisfies S-S² PSD. The source derives S≤I by spectral calculus rather than assuming a cap.
- The actual uniform average 2^(-n) sum_x rho_x is proved PSD and trace one. Its derived operator cap 2^(-n)I bounds every actual eigenvalue and implies -sum lambda log lambda≥n log2. Conversion to bits uses log2>0.
- The result covers arbitrary finite-dimensional mixed density encodings and binary POVMs for every requested bit, under exact retrieval for every word. The ensemble is the uniform law of independent fair bits; nonuniform source entropy is a separate statement.
- Zero eigenvalues are handled explicitly; n=0 reduces to nonnegative entropy of one normalized density, with no bit test required. Empty carrier cannot satisfy trace one. No entropy conclusion or support orthogonality is supplied as a premise.

This closes the original mixed-ensemble entropy claim, beyond the earlier storage-dimension theorem. No semantic repair is requested.
