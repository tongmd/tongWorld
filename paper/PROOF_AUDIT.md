# Proof audit

**170 public theorems in 14 modules pass the complete pinned Lean 4.19.0 build and axiom audit.** Every public theorem is present in the explicit audit; the downloaded report and local/compiled source hashes agree. Only `propext`, `Classical.choice`, and `Quot.sound` occur, with no proof placeholders.

Overall status: **WARN for complete-manuscript formalization; PASS for the checked finite library.** The continuous analytic reconstruction chains are not all Lean-certified, and the physical selection claims remain hypotheses. Their status is explicit in the [40-item dependency ledger](PROOF_SKELETON.md). This status does not convert an imported theorem, a paper calculation, or an empirical premise into a new kernel-checked result.

## Substantive repairs

- Representation selection now has a normalized joint-world model, exact covariance criterion, class-gain formula, finite concentration bounds, and an exact counterexample.
- Sublinear-score concentration, whole-simplex Gibbs minimization, finite-DAG construction, full finite spectral thresholds, and clock reconstruction have complete proofs.
- The exact lattice count supplies parity and boundary corrections, with an explicit interior regime for continuum approximation.
- Detector accuracy is proved for the actual Bernoulli-product PMF. Quantum results use actual complex kernels/matrices; binary entropy now closes the information-bound implication.
- Stationarity, the p=1/2 comparator exception, positive transfer spacing, the scalar zero mode, nonzero WKB amplitude, and zero-tangent lapse behavior are handled at their application sites.
- The induced curvature derivation separates the small-parameter expansion, UV interval, and subtraction convention, then derives the stated metric equation with its stress-tensor convention.

## Independent review and evidence

Fresh source reviewers checked the time/geometry, physical consequences, observer/decision, statistical/information, Hermitian-cone, and continuum derivation subsets. They read actual definitions/proofs and inspected boundary cases; their reports state their own scope and hashes. The compiler run is a separate validation, not inferred from reviewer agreement.

Raw reviews are preserved in [.aris/traces/proof-checker/20261201](.aris/traces/proof-checker/20261201). The statistical review identified stale public coverage documentation; it was rewritten and independently closed against the exact inventory, source hashes, and axiom report. [Machine-readable audit](PROOF_AUDIT.json) contains input hashes, individual findings, review identities and unresolved obligations. [Build report](../docs/BUILD_STATUS.md) links the actual axiom output.

## Remaining obligations

The ledger distinguishes the unformalized analytic chains—Gaussian differential entropy, full spectral/ergodic and continuum arguments, field variations and gravitational reconstruction—from open physical questions. The most important physical obligation is to demonstrate positive covariance between observer weight and genuinely temporal structure in a specified ensemble, followed by a justified common continuum limit. No theorem currently proves those premises for our universe.
