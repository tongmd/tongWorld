# TongWorld

[![Verify TongWorld](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

**A Computational and Anthropic Framework for Emergent Physics** — Tong Zhang, working paper, 2026-12-02.

A timeless universe of relational patterns, computational crystallization, observer selection, common measurable clocks, causal geometry, and conditional quantum/gravitational reconstruction. The framework is a research proposal, not a completed theory of all physics.

![Observer-conditioned selection in a timeless relational ensemble](paper/figures/teaser.png)

- [Paper (PDF)](paper/TongWorld.pdf) · [Direct PDF download](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/TongWorld.pdf) · [LaTeX source](paper/TongWorld.tex). The teaser uses the built-in image-generation tool; the other six figures use TikZ/PGFPlots. [Figure prompt and generation record](paper/figures/teaser.generation.json).
- [Formalization coverage and limitations](docs/FORMALIZATION.md).
- [Lean source](TongWorld/) · [axiom audit](Audit.lean).

## Order selection theorem

Section 5 and Appendix B prove a finite mechanism for common dependency order. The ensemble contains every tournament on n vertices. Independent local Boolean tasks must be satisfied with a freshly sampled intervention budget. Ordered worlds need no repair; every cyclic world has failure probability at least q₀/(8n³), where q₀ is the chance of zero budget. Conditioning on N successful tasks gives

$$
P(\mathrm{ordered}\mid\mathrm{successes})\geq
\frac{n!}{n!+(2^{\binom n2}-n!)(1-q_0/(8n^3))^N}.
$$

The probability tends to one at fixed n. The order is reconstructed from predecessor counts. The proof includes all allowed repairs and all competing worlds, and persists under arbitrary positive clamp prices and independent local laws with full support. Shared budgets, full budgets and all-copy rules give explicit controls. The selected object is a common logical order within each world; metric duration and spacetime geometry require additional premises.

[中文证明说明](docs/ORDER_SELECTION.zh.md) · [Main formal theorem](TongWorld/TemporalSelectionMain.lean) · [Operational model](TongWorld/TemporalSelectionModel.lean) · [Robustness](TongWorld/TemporalSelectionRobustness.lean) · [Shared-budget counterexample](TongWorld/SharedBudgetControl.lean).

## Verification status

**1002 public theorems across 152 modules pass the complete build and axiom audit.** The independent kernel scan checks 2268 theorem declarations, including private and generated helpers. The manuscript is 86 pages.

The formal library covers finite and continuous probability, clocks and causal geometry, spectral operators with explicit unbounded domains, quantum information, and actual field and metric actions. The [build report](docs/BUILD_STATUS.md) gives the checked declaration counts, exact source hashes and complete axiom output. The [44-item claim ledger](paper/PROOF_SKELETON.md) states each mathematical result's scope and physical premises.

The major continuous chains now include the ergodic clock limit, Gaussian normalizers and moments, heat resolvents, spectral logarithm and strong evolution, actual recursive random-access channels, mixed-state storage bounds, field stationarity, and the Einstein–Hilbert equation with the stated matter-action convention. The [coverage document](docs/FORMALIZATION.md) links these constructions to their source modules.

The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats the Lean and paper checks on every push. The source inventory checks module and public-theorem coverage. The kernel scan traverses every safe project declaration, including private and generated proofs and unused definitions, and rejects unapproved axioms. The complete run also checks its proof-input hashes.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. From the project root:

```sh
git clone https://github.com/tongmd/tongWorld.git
cd tongWorld
lake exe cache get
make check
```

Run `make lean` or `make paper` independently. The Lean target builds every module and writes public and kernel reports to `build/axioms.log` and `build/kernel-audit.log`, with the exact inputs in `build/proof-source-hashes.json`. The LaTeX target generates `paper/TongWorld.pdf`. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies; keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

The CI workflow checks Lean and the paper independently and uploads the PDF, both axiom reports and source hashes. Do not infer proof validity from the presence of a file or a CI configuration.

## Scope

The library certifies mathematical consequences of explicit hypotheses. Extension of the finite intervention result to physical clocks, continuum emergence, operational interpretation and gravitational dominance remain physical research questions. Named external background results, including full quantum-field reconstruction and curved-manifold heat coefficients, are identified separately from the proofs supplied here. Local action stationarity and its Einstein equation are checked under the ledger’s precise regularity and boundary assumptions.
