# TongWorld

**A Computational and Anthropic Framework for Emergent Physics** — Tong Zhang, working paper, 2026-12-01.

A timeless universe of relational patterns, computational crystallization, observer selection, common measurable clocks, causal geometry, and conditional quantum/gravitational reconstruction. The framework is a research proposal, not a completed theory of all physics.

- [Paper (PDF)](paper/TongWorld.pdf) · [LaTeX source](paper/TongWorld.tex) (all seven figures are native TikZ/PGFPlots).
- [Formalization coverage and limitations](docs/FORMALIZATION.md).
- [Lean source](TongWorld/) · [axiom audit](Audit.lean).

## Verification status

**LaTeX:** compiled locally (see `docs/BUILD_STATUS.md`). **Lean:** source authored, but not kernel-checked in the authoring environment: Lean/Lake was unavailable and the toolchain download failed. A GitHub Actions workflow is provided to build the project and inspect its theorem dependencies. There is no claim of a successful Lean build until an actual run passes. No proof is intentionally replaced by an admitted theorem or a user-defined axiom.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. From the project root:

```sh
lake exe cache get
make check
```

Run `make lean` or `make paper` independently. The Lean target runs `lake build` and writes an axiom report to `build/axioms.log`. The LaTeX target generates `paper/TongWorld.pdf`. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies; keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

The CI workflow checks Lean and the paper independently and uploads the PDF and axiom-audit log. Do not infer proof validity from the presence of a file or a CI configuration.

## Scope

The code concerns mathematical consequences of explicit hypotheses, including a finite non-identifiability theorem, geometric selection, finite reachability, a scalar version of volume rigidity, light-cone invariance, and conditional quantum-information algebra. The observer-to-physical-time bridge, full quantum reconstruction, 3+1-dimensional continuum emergence and Einstein dynamics are not verified theorems of this project. The paper explains why these remain physical hypotheses.

## Publish the prepared repository

The project archive contains an initial local Git commit. If the remote does not exist, authenticate GitHub CLI under the intended account and run the following from the extracted `tongWorld` directory:

```sh
gh auth login
gh repo create tongmd/tongWorld --private --source=. --remote=origin --push
```

The example chooses private visibility for the unpublished working paper. Change `--private` to `--public` only if you intend to release it openly. GitHub Actions will run on the pushed commit; inspect the actual run results before calling any proof kernel-verified.
