# Reproducing the results

[Project home](../README.md) · [Research notes](RESEARCH_NOTES.md)

[Verification workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) · [Makefile](../Makefile) · [Proof notes](PROOFS.md)

## Small observer checks

Use Python 3.10 or later. Run the following from the repository root.

```sh
python3 scripts/check_observer_small_arrays.py
```

For a tolerance of 0.15 the pass probability is `837/10000`. For three possible outcomes and two profiles, 4,941 of the 531,441 arrays pass. [Calculation](../paper/derivations/observer-general.tex) · [Interactive test](https://world.stonezhang.com/#tab-observer)

## Build the papers and verify Lean

Install Git, Make, Python 3, [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. These commands build and check a fresh checkout.

```sh
git clone https://github.com/tongmd/tongWorld.git shared-laws
cd shared-laws
lake exe cache get
make check
```

| Target | What it does |
| --- | --- |
| `make selection` | Check the [overview proofs](../Selection/) and their axiom dependencies. |
| `make paper` | Build the five manuscripts into [paper/](../paper/). |
| `make verified` | Regenerate the theorem inventory, check the note references and build the [eight proof notes](../paper/verified/). |
| `make lean` | Compile the library and audit its axiom dependencies. |
| `make check` | Run all four targets. |

### Reading the results

The reference checker resolves file names and declarations. The proof check itself is `make lean`. An equivalent batch query for the public axiom lists is `lake env lean scripts/PublicAudit.lean` after `lake build TongWorld`. The standard CI path retains `Audit.lean` and the independent whole-environment scan.

The Lean target builds every module and writes public and kernel reports to `build/axioms.log` and `build/kernel-audit.log`, with the exact inputs in `build/proof-source-hashes.json`. The LaTeX target builds all five manuscripts in `build/latex-intermediates/`. It copies the five active PDFs to `paper/`. The original releases are indexed in the archive. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies. Keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

CI uploads the PDFs and audit logs. It runs several numerical experiments twice and compares the output hashes.

## Numerical experiments

Reproduce the [numerical results](../experiments/order_selection_results.json) and [vector figures](../paper/figures/order_selection_experiments.pdf) with Python 3, NumPy, and Matplotlib.

```sh
python3 scripts/run_crystallization_experiments.py
python3 scripts/run_order_selection_experiments.py
python3 scripts/run_hierarchical_selection_experiments.py
python3 scripts/run_modular_hierarchy_experiments.py
```

The larger observer studies use NumPy, SciPy and Matplotlib.

```sh
python3 scripts/run_observer_constraints_experiments.py
python3 scripts/run_observer_controls.py
```

The [workflow](../.github/workflows/build.yml) also lists the dependencies and commands for the multiscale, Fourier and topological experiments.
