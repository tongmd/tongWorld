# Independent source review: recursive random-access channel

Verdict: PASS for the exact stated results. One final composition wrapper remains to identify the all-node recursive decoder joint law with the path-noise pushforward.

The recursive tree implements one transmitted root bit, branch-dependent Bob decoding, and a selected leaf. The proved decode_error identity reduces the actual decoded bit to the selected leaf XOR the path-error parity. RandomAccessSampling defines one noise variable for every internal node, proves selected-path injectivity and the resampling identities, and sums the success event over the entire product noise space. Unused errors are marginalized algebraically.

BinaryChannelEntropy independently constructs the fair-input XOR joint law from the actual path-noise product law. It derives both fair marginals, the joint entropy and mutual information (in nats), including deterministic endpoints. Its information-causality theorem assumes the operational one-bit information budget for every recursive depth and concludes the squared CHSH bound. The probability and independence conditions remain visible. No final entropy or desired correlation bound is assumed directly.

Composition issue: the current binary joint law uses Fin n path errors, whereas the sampled decoder theorem uses NoiseNode n errors on the full tree. There is no source theorem yet identifying the full-tree fair-input decoded joint with this binary law. This can be closed using a tree family t(x) whose requested leaf equals x, the already-proved full-tree success mass, and normalization for its complementary failure event. This is a missing wrapper, not a contradiction in the current results.

Compiler evidence: parent reported prior passes. The reviewer inspected actual source, not a proof summary, and did not independently compile the latest tiny wrapper additions.

- `TongWorld/RandomAccessProtocol.lean`: `c597b2420c4b9efccae1d90e5fe6240df90ff90a2371733ce89c995bf8485c88`
- `TongWorld/RandomAccessSampling.lean`: `fe377dbd28164b85cbcad5defe2377b0974743f78fbddd2bd0130676d1c46558`
- `TongWorld/BinaryChannelEntropy.lean`: `3dc41ad51829250b0b1357e84b286a48fca374a4ba2f7599be7678ce4e4fc0b9`
