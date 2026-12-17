# From Local Records to Shared Laws

[**Read the overview paper**](paper/SharedLaws.pdf) · [LaTeX](paper/SharedLaws.tex) · [Lean proofs](Selection/) · [Interactive studies](https://world.stonezhang.com/) · [中文示例](docs/RESEARCH_NOTES.md#一个具体例子)

Two clocks in one laboratory complete exactly a hundred cycles to one. What warrants predicting the same ratio in a second laboratory?

This project asks which regularities follow from the observations a system must support. The [overview](paper/SharedLaws.pdf) starts with independent signs, follows the argument through collective order, clocks and geometry, and ends with [experiments that could distinguish competing explanations](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/SharedLaws.pdf#page=12).

## Three results on selection

An observer reads up to $k$ of $N$ independent fair signs and accepts some worlds. After acceptance, sample two distinct sites uniformly from the **whole** world. Write $C_N$ for their mean product. Two sites known to be unread remain independent.

| Overview | Result | Lean 4 |
| --- | --- | --- |
| [§3](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/SharedLaws.pdf#page=3) | At fixed acceptance probability, keep the largest absolute sums and randomize at ties. The optimum is at most $k(k-1)/(N(N-1))$. | [Threshold and attainment](Selection/Transcript.lean#L164) |
| [§4](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/SharedLaws.pdf#page=4) | If $k/N$ tends to $α$ and $C_N$ tends to $c>0$, the least exponential cost per site is $α I(√c/α)$, where $I$ is the fair-sign rate function. | [Lower bound](Selection/Rate.lean#L102) · [Construction](Selection/Sharp.lean#L82) |
| [§5](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/SharedLaws.pdf#page=5) | Ask whether one bit describes all signs with error fraction at most $δ<1/2$. Every fixed sample converges to a fair shared bit with independent flips of probability $δ$. | [Counting](Selection/Transcript.lean#L68) · [Rate](Selection/Ball.lean#L31) · [Total variation](Selection/OneBit.lean#L124) |

The shared bit emerges from the accepted records. The scope of the test is an input. Why would two laboratories have to satisfy the same constraint? That is the next research question.

## One observation, two predictions

A record contains four readings between 0 and 1. It passes if the largest and smallest readings differ by at most 0.30. Flip a fair coin. On heads, draw four independent uniform readings. On tails, keep drawing sets of four until one passes.

The first record passes. What is the chance that the next one passes too?

| How the rule is chosen | Chance of a second pass |
| --- | ---: |
| Toss a fresh coin for each record | 54.2% |
| Use the same coin toss for both records | 92.9% |

The first record has the same distribution in both experiments. A pass makes tails more likely. That helps predict the next record only if the same toss determines how both records are drawn.

[Change the tolerance](https://world.stonezhang.com/#tab-observer) · [See the calculation](https://world.stonezhang.com/papers/ObserverConstraints.pdf#page=2)

## Companion work

The monograph [*Selection and Reconstruction in Random Constraint Systems*](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/TongWorld.pdf#page=10) maps the main results. [Table 7](https://raw.githubusercontent.com/tongmd/tongWorld/main/paper/TongWorld.pdf#page=70) lists the extra assumptions needed to reconstruct clocks, geometry and physical laws.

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

Run `lake exe cache get` and `make selection` to check the [overview supplement](Selection/). The [proof guide](Selection/README.md) states where the mathematical model enters. The new declarations have their own axiom check.

The [eight proof notes](docs/PROOFS.md) pair mathematical arguments with their [Lean 4 definitions and theorems](TongWorld/). Lean checks each statement under its stated assumptions. For example, the order theorem explains how a task can select a common dependency order. Obtaining a physical clock from that order remains an open problem.

Run the observer example from the repository root with Python 3.10 or later. It uses only the standard library.

```sh
python3 scripts/check_observer_small_arrays.py
```

Look for `837/10000`, the probability that four independent uniform readings pass before conditioning.

[Build the papers and check the proofs](docs/REPRODUCING.md) · [Build record](docs/verification/current-build.json) · [![Verify proofs](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

---

[Citation](CITATION.cff) · [Apache 2.0](LICENSE) · [Attributions](NOTICE) · [Project website](https://world.stonezhang.com/)
