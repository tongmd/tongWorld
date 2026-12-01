# Independent source review: completed RAC channel chain

Verdict: PASS for the full stated chain. This supersedes the composition issue in `continuum-review-rac-chain.md` at the hashes below.

`sampledRecursiveChannelJoint` now directly sums the actual recursive decoder output over the error bits of every internal node. The tree family t(x) has the requested leaf equal to the fair input x. Other leaves and Alice outputs are arbitrary. Its equality theorem obtains the diagonal mass from `sampled_recursive_success` and the off-diagonal mass from the normalized complementary event, then identifies this all-node joint with `recursiveChannelJoint`. The latter was already derived from the path-noise XOR pushforward. No desired channel law is inserted as a premise.

The remaining chain computes the fair marginals, joint entropy and mutual information from explicit finite sums, and uses the operational information-causality hypothesis at every depth to establish the squared CHSH bound. The fair requested input, independent isotropic noise and information-causality budget remain explicit assumptions. Algebraic identities outside |E|≤1 concern signed weights; the physical probability interpretation is accompanied by nonnegativity lemmas.

Compiler evidence: parent reported the latest primary build passed in `20261201T174719.946375Z-9183`, including the Sampling nonnegativity addition. This review is an independent semantic source inspection, not an independent compiler rerun.

- `TongWorld/RandomAccessProtocol.lean`: `c597b2420c4b9efccae1d90e5fe6240df90ff90a2371733ce89c995bf8485c88`
- `TongWorld/RandomAccessSampling.lean`: `fe377dbd28164b85cbcad5defe2377b0974743f78fbddd2bd0130676d1c46558`
- `TongWorld/BinaryChannelEntropy.lean`: `b87235bcb190048975d2b1862eb1efaa213ab44dd78f7639ee281e007f723939`
