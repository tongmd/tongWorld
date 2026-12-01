# TongWorld

[![Verify TongWorld](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

**A Computational and Anthropic Framework for Emergent Physics** — Tong Zhang, working paper, 2026-12-01.

A timeless universe of relational patterns, computational crystallization, observer selection, common measurable clocks, causal geometry, and conditional quantum/gravitational reconstruction. The framework is a research proposal, not a completed theory of all physics.

![Observer-conditioned selection in a timeless relational ensemble](paper/figures/teaser.png)

- [Paper (PDF)](paper/TongWorld.pdf) · [LaTeX source](paper/TongWorld.tex). The teaser uses the built-in image-generation tool; the other six figures use TikZ/PGFPlots. [Figure prompt and generation record](paper/figures/teaser.generation.json).
- [Formalization coverage and limitations](docs/FORMALIZATION.md).
- [Lean source](TongWorld/) · [axiom audit](Audit.lean).

## Verification status

**170 public theorems across 14 modules pass the pinned Lean 4.19.0 build and axiom audit.** The expanded manuscript is 46 pages and compiles without overfull boxes or unresolved references. [Checked source hashes and axiom report](docs/BUILD_STATUS.md) · [40-item claim ledger](paper/PROOF_SKELETON.md) · [proof review](paper/PROOF_AUDIT.md).

The central additions are an exact observer/world selection criterion, finite concentration and resource-response bounds, constructive shared-clock reconstruction, exact causal-diamond counting, detector accuracy, and actual complex quantum matrix proofs. The continuous analytic reconstructions and physical hypotheses have separate status in the ledger.

The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats both the Lean and paper checks on every push. The inventory guard checks that every public theorem is included in the axiom audit.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. From the project root:

```sh
git clone https://github.com/tongmd/tongWorld.git
cd tongWorld
lake exe cache get
make check
```

Run `make lean` or `make paper` independently. The Lean target runs `lake build` and writes an axiom report to `build/axioms.log`. The LaTeX target generates `paper/TongWorld.pdf`. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies; keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

The CI workflow checks Lean and the paper independently and uploads the PDF and axiom-audit log. Do not infer proof validity from the presence of a file or a CI configuration.

## Scope

The library certifies mathematical consequences of explicit hypotheses. The observer-to-physical-time bridge, full quantum field reconstruction, Lorentzian continuum emergence and Einstein dynamics remain research obligations. The paper develops their conditional analytic steps and names the missing physical inputs.
