# Proof audit

**824 public theorems in 137 modules pass the complete pinned Lean 4.19.0 build.** The independent kernel audit checks 2013 theorem declarations, including private and generated helpers, and traverses all 2492 safe project declarations, including unused proof-valued definitions. Both audits admit only `propext`, `Classical.choice`, and `Quot.sound`. A before/after source guard binds the run to unchanged proof inputs.

Status: **PASS for the mathematical scope stated in the [40-item ledger](PROOF_SKELETON.md)**. Named external background theorems and physical hypotheses retain their explicit status. This report does not count an unproved axiom, a prose calculation or an empirical premise as a Lean result.

## Completed mathematical chains

- Actual normalized selection laws, continuous posterior updates, entropy and rank optimization.
- Ergodic clocks, causal order/volume rigidity, full diamond volume, continuous paths and the constructed Jacobi mechanical clock.
- Gaussian integrals and moments, matrix heat resolvents, controlled Green asymptotics and both continuum resolvent identities on Schwartz sources.
- Hilbert completion, bounded spectral representation, maximal self-adjoint logarithmic generators, strong evolution and constructed relational clocks.
- Predictive output words, actual CFC entropy and tensor powers, exact storage dimensions and original mixed-ensemble entropy bounds, recursive decoder probabilities and explicit classical/quantum CHSH attainment.
- Actual amplitude/phase, Maxwell and scalar action variations, wave dispersion, the WKB-to-characteristic free-particle action chain and nonrelativistic remainder.
- Actual nonlinear metric families, curvature derivatives, admissible compact tensor tests and Einstein–Hilbert stationarity with matter.
- Constructed computational countermodels, sampling tables and lattice dispersion.

## Independent review

Fresh reviewers inspected actual definitions, hypotheses and proof chains. Reports retain their source hashes and distinguish the reviewer’s scope from compiler evidence. Substantive repairs include deriving the original-space unbounded generator and its domain, summing the actual all-node decoder law, constructing every admissible metric test, and differentiating the actual field and metric actions. The source reviews and closed findings are preserved in [.aris/traces/proof-checker/20261202](.aris/traces/proof-checker/20261202).

[Machine-readable audit](PROOF_AUDIT.json) records review artifacts and manuscript input hashes. The [build report](../docs/BUILD_STATUS.md) supplies the complete compiler output, both axiom reports and proof hashes. Earlier reviews remain historical records and are superseded where a later hash-specific closeout resolves their findings.

## External inputs and physical questions

The full OS quantum-field theorem, general modular theory, manifold heat coefficients and other explicitly cited classification theorems are named background inputs. Their complete general proofs are not included in this library. The checked applications state their analytic premises explicitly.

Selection of physical structure in a specified primordial ensemble and its physical interpretation remain research questions. The formalization proves deductions from these premises; it does not prove that our universe satisfies them. P40 remains open.
