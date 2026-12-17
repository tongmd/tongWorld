# TongWorld

**When does a pattern in one observation help predict the next?**

TongWorld studies what an observer can infer about a hidden system from the tests it passes. The same question arises when looking for order in a random graph, alignment among angles, or a common clock in a world with no built-in time.

[Read the monograph](https://world.stonezhang.com/papers/TongWorld.pdf) · [Try the observer test](https://world.stonezhang.com/#tab-observer) · [Explore the theorems](https://world.stonezhang.com/#theorems) · [中文示例](docs/RESEARCH_NOTES.md#一个具体例子)

## One observation, two predictions

A record contains four readings between 0 and 1. It passes if the largest and smallest readings differ by at most 0.30. Flip a fair coin. On heads, draw four independent uniform readings. On tails, keep drawing sets of four until one passes.

The first record passes. What is the chance that the next one passes too?

| How the rule is chosen | Chance of a second pass |
| --- | ---: |
| Toss a fresh coin for each record | 54.2% |
| Use the same coin toss for both records | 92.9% |

The first record has the same distribution in both experiments. A pass makes tails more likely. That helps predict the next record only if the same toss determines how both records are drawn.

[Change the tolerance](https://world.stonezhang.com/#tab-observer) · [See the calculation](https://world.stonezhang.com/papers/ObserverConstraints.pdf#page=2)

## What to read

Start with [*Selection and Reconstruction in Random Constraint Systems*](https://world.stonezhang.com/papers/TongWorld.pdf#page=10). Section 1.2 maps the main results. [Table 7](https://world.stonezhang.com/papers/TongWorld.pdf#page=70) lists the extra assumptions needed to reconstruct clocks, geometry and physical laws.

| Question | Full argument |
| --- | --- |
| When does a good fit carry over to fresh observations? | [Posterior prediction](https://world.stonezhang.com/papers/ObserverConstraints.pdf) |
| How many three-vertex components survive repeated tests? | [Random tournaments](https://world.stonezhang.com/papers/OrderSelection.pdf) |
| When do local comparisons make angles align? | [Phase transitions and Fourier modes](https://world.stonezhang.com/papers/ConfigurationStatisticalMechanics.pdf) |
| Can approximation costs reveal the group behind an addition table? | [Arithmetic tensor geometry](docs/ARITHMETIC.md) |

[All manuscripts and LaTeX sources](paper/) · [Research notes](docs/RESEARCH_NOTES.md) · [Open questions](docs/RESEARCH_NOTES.md#open-extensions)

![Circle phases and the shift in the free-energy minimum as the interaction grows](assets/animations/crystallization_phase_transition.gif)

*As the interaction grows, the angles begin to align. The free-energy minimum moves away from zero as γ crosses 1.* [More examples and figures](docs/EXAMPLES.md)

## Proofs and reproducibility

The [eight proof notes](docs/PROOFS.md) pair mathematical arguments with their [Lean 4 definitions and theorems](TongWorld/). Lean checks each statement under its stated assumptions. For example, the order theorem explains how a task can select a common dependency order. Obtaining a physical clock from that order remains an open problem.

Run the observer example from the repository root with Python 3.10 or later. It uses only the standard library.

```sh
python3 scripts/check_observer_small_arrays.py
```

Look for `837/10000`, the probability that four independent uniform readings pass before conditioning.

[Build the papers and check the proofs](docs/REPRODUCING.md) · [Build record](docs/verification/current-build.json) · [![Verify TongWorld](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

---

[Cite TongWorld](CITATION.cff) · [Apache 2.0](LICENSE) · [Attributions](NOTICE) · [Project website](https://world.stonezhang.com/)
