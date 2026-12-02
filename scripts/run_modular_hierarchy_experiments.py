#!/usr/bin/env python3
"""Reproduce the modular tournament census, posteriors, and scaling figure."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial
import json
import os
import tempfile

import numpy as np

from run_hierarchical_selection_experiments import (
    ROOT, DENOMINATOR, N_VERTICES, cycle_catalog, scc_depth,
)

LABELS = ("DAG", r"$\mathcal{H}_{6,1}$", r"$\mathcal{H}_{6,2}$", "Other FVS 1", "Other FVS ≥ 2")
COLORS = ("#0072B2", "#009E73", "#D55E00", "#775784", "#646464")
P = Fraction(1, 2 * N_VERTICES**3)
CRITICAL = [1 - (1 - P)**m for m in (1, 2)]


def has_two_bits(world, edges, n):
    """A four-state fixed-point set exists iff the difference graph has a 4-clique."""
    parents = [0] * n
    for j, (u, v) in enumerate(edges):
        if world & (1 << j):
            parents[v] |= 1 << u
        else:
            parents[u] |= 1 << v
    admissible = {mask for mask in range(1, 1 << n) if all(
        not (mask & (1 << v)) or mask & parents[v] for v in range(n))}
    # Translate one state to zero. Search the remaining three in increasing order.
    for a in sorted(admissible):
        neighbors = sorted(b for b in admissible if b > a and a ^ b in admissible)
        if any(b ^ c in admissible for b, c in combinations(neighbors, 2)):
            return True
    return False


def enumerate_tournaments():
    """Classify by directed triangles, cross-checking every old census bin."""
    n = N_VERTICES
    edges = tuple(combinations(range(n), 2))
    catalog = tuple(cycle_catalog(edges))
    old_counts, counts = Counter(), Counter()
    for world in range(1 << len(edges)):
        cycles = [(length, mask) for length, mask, ones, zeros in catalog
                  if world & (ones | zeros) == ones]
        triangles = [mask for length, mask in cycles if length == 3]
        pairs = sum(not (a & b) for a, b in combinations(triangles, 2))
        common = (1 << n) - 1
        for triangle in triangles:
            common &= triangle
        fvs = 0 if not triangles else 1 if common else 2 if any(
            all(triangle & ((1 << a) | (1 << b)) for triangle in triangles)
            for a, b in edges) else 3
        depth = scc_depth(world, edges)
        fail = 2 * sum(n**(n - length) for length, _ in cycles) - pairs
        old_group = 0 if not cycles else 1 if fvs == 1 else 3 if pairs else 2
        old_counts[old_group, depth, fvs, fail, pairs] += 1
        group = (0 if not triangles else 1 if len(triangles) == 1
                 else 2 if len(triangles) == 2 and pairs
                 else 3 if fvs == 1 else 4)
        # Local truth tables extend exactly when no pair of states gives the
        # same input pattern and different outputs at any vertex.
        capacity = 0 if not triangles else 2 if fvs >= 2 and (
            pairs or has_two_bits(world, edges, n)) else 1
        counts[group, depth, fvs, fail, pairs, capacity] += 1

    prior = json.loads((ROOT / "experiments/hierarchical_selection_results.json").read_text())
    assert prior["task_probability_denominator"] == DENOMINATOR
    assert [list(k) + [v] for k, v in sorted(old_counts.items())] == prior["census_rows"]
    return counts


def giant_examples():
    examples = []
    for n in (4, 5, 6):
        # Increasing edges except for (n-1) -> 0. Every cycle contains 0,
        # the endpoints, and a nonempty increasing subset of the middle vertices.
        failure = sum(Fraction(comb(n - 2, k), 2 * n**(k + 2)) for k in range(1, n - 1))

        def edge(u, v):
            return u < v and (u, v) != (0, n - 1) or (u, v) == (n - 1, 0)

        cycles = []
        for k in range(3, n + 1):
            for vertices in combinations(range(n), k):
                for rest in permutations(vertices[1:]):
                    cycle = (vertices[0], *rest)
                    if all(edge(u, v) for u, v in zip(cycle, cycle[1:] + cycle[:1])):
                        cycles.append(cycle)
        assert all(0 in cycle for cycle in cycles)
        assert tuple(range(n)) in cycles and (0, 1, n - 1) in cycles
        assert sum(Fraction(1, 2*n**len(cycle)) for cycle in cycles) == failure
        examples.append({"n": n, "fvs": 1, "depth": 1,
                         "zero_budget_failure": str(failure), "one_budget_failure": "0"})
    return examples


def posterior(scores, counts, groups, episodes):
    """Evaluate the full exact-likelihood sum in stable floating point."""
    if episodes == 0:
        weights = counts
    else:
        with np.errstate(divide="ignore"):
            log_weights = np.log(counts) + episodes * np.log(scores)
        weights = np.exp(log_weights - log_weights.max())
    return np.bincount(groups, weights=weights, minlength=5) / weights.sum()


def evaluate():
    table = enumerate_tournaments()
    rows = np.array([(*key, count) for key, count in sorted(table.items())])
    groups, depth, fvs, failure, _, capacity, counts = rows.T
    summaries = []
    for i in range(5):
        mask = groups == i
        summaries.append({"worlds": int(counts[mask].sum()),
                          "depths": sorted(set(depth[mask].tolist())),
                          "min_failure_numerator": int(failure[mask].min())})
    assert [s["worlds"] for s in summaries] == [720, 960, 80, 11520, 19488]
    assert [s["min_failure_numerator"] for s in summaries] == [0, 432, 863, 936, 1968]
    for m in range(3):
        assert summaries[m]["worlds"] == comb(6 - 2*m, m) * factorial(6) // 3**m
    examples = giant_examples()
    example_six = int(Fraction(examples[-1]["zero_budget_failure"]) * DENOMINATOR)
    assert (3, 1, 1, example_six, 0, 1) in table

    phases = []
    for m, critical in enumerate(CRITICAL, 1):
        grid = sorted(set(Fraction(i, 50_000) for i in range(401)) | {critical})
        ratio = Fraction(summaries[m]["worlds"], summaries[0]["worlds"] + summaries[m]["worlds"])
        phases.append({"m": m, "critical": str(critical), "coexistence_modular_mass": str(ratio),
                       "lambda": list(map(float, grid)),
                       "limit_modular_mass": [float(ratio if x == critical else x > critical)
                                              for x in grid]})
    episodes = np.unique(np.r_[0, np.geomspace(1, 100_000, 200).astype(int)])
    graded = []
    for m, margins in enumerate(((P/2, P/4), (2*P, P/2), (3*P, 2*P))):
        exact_scores = []
        for fail, bits in zip(failure, capacity):
            score = 1 - Fraction(int(fail), DENOMINATOR)
            for k, margin in enumerate(margins, 1):
                if bits < k:
                    score *= 1 - margin
            exact_scores.append(score)
        winner = {score for score, group in zip(exact_scores, groups) if group == m}
        assert len(winner) == 1
        best = winner.pop()
        runner_up = max(score for score, group in zip(exact_scores, groups) if group != m)
        assert runner_up < best
        # Check the requested threshold with integers using the worst loser.
        # The prior is uniform, so the deficit bound retains the class counts.
        ratio = runner_up / best
        population = summaries[m]["worlds"]
        n_last = int(episodes[-1])
        assert (1000 * (int(counts.sum()) - population) * ratio.numerator**n_last
                < population * ratio.denominator**n_last)
        scores = np.array(exact_scores, dtype=float)
        history = [posterior(scores, counts, groups, int(episode)) for episode in episodes]
        mass = [float(row[m]) for row in history]
        deficit = [float(sum(row[i] for i in range(5) if i != m)) for row in history]
        graded.append({"m": m, "margins": list(map(str, margins)), "target_mass": mass,
                       "target_deficit": deficit, "best_score": str(best),
                       "runner_up_score": str(runner_up)})
    c = Fraction(1, 16)
    size = list(range(6, 301))
    # At exact equality choose the larger of the two adjacent maximizers.
    power = [sum(k**4 <= 2 * c * n**3 for k in range(1, n//3 + 1)) for n in size]
    linear = [n//6 for n in size]
    return {"denominator": DENOMINATOR, "summaries": summaries, "census_rows": rows.tolist(),
            "census_columns": ["class", "scc_depth", "fvs", "zero_budget_failure_numerator",
                               "one_budget_failure_numerator", "capacity_capped_at_two", "worlds"],
            "giant_examples": examples, "phase": phases, "graded": graded,
            "graded_episodes": episodes.tolist(), "scaling": {
                "n": size, "c": str(c), "power_modules": power, "linear_modules": linear,
                "power_depth": [n - 2*m for n, m in zip(size, power)],
                "linear_depth": [n - 2*m for n, m in zip(size, linear)],
                "nested_n": [3**k for k in range(1, 6)], "nested_depth": list(range(1, 6))}}


def plot(data, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import MultipleLocator

    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "axes.spines.top": False,
                         "axes.spines.right": False, "axes.titleweight": "bold",
                         "legend.fontsize": 8})
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.3), layout="constrained")
    ax = axes[0, 0]
    for phase, color in zip(data["phase"], COLORS[1:]):
        x = float(Fraction(phase["critical"])) * 1000
        # Plot the two sides of the jump and the exact coexistence mass.
        ax.plot([0, x], [0, 0], color=color, lw=1.7,
                linestyle="--" if phase["m"] == 2 else "-", label=LABELS[phase["m"]])
        ax.plot([x, 8], [1, 1], color=color, lw=1.7,
                linestyle="--" if phase["m"] == 2 else "-")
        ax.vlines(x, 0, 1, color=color, linestyle=":", alpha=.6)
        ax.scatter(x, float(Fraction(phase["coexistence_modular_mass"])), color=color, zorder=3)
    ax.set(xlim=(0, 8), ylim=(-.09, 1.1), xlabel=r"Memory weight $\lambda$ ($10^{-3}$)",
           ylabel="Limiting modular mass", title="(a) Exact phase boundaries")
    ax.legend(loc="center right", frameon=False)

    ax = axes[0, 1]
    for i, (label, color) in enumerate(zip(LABELS, COLORS)):
        points = sorted({(row[3] / data["denominator"] * 1000, row[1])
                         for row in data["census_rows"] if row[0] == i})
        ax.scatter(*zip(*points), color=color, s=19, label=label, alpha=.76)
    ax.set(xlabel=r"Zero-budget failure probability ($10^{-3}$)", ylabel="SCC depth",
           ylim=(.7, 6.3), title="(b) Rigidity across all tournaments")
    ax.yaxis.set_major_locator(MultipleLocator(1))
    ax.legend(frameon=False, loc="upper right", ncol=2)

    ax = axes[1, 0]
    for row, color in zip(data["graded"], COLORS):
        ax.plot(data["graded_episodes"], row["target_mass"], color=color,
                label=LABELS[row["m"]], lw=1.7)
    ax.axhline(.999, color="#777777", lw=.8, ls=":")
    ax.set(xscale="symlog", xlim=(0, 100_000), ylim=(-.04, 1.08), xlabel="Episodes",
           ylabel="Target posterior mass", title="(c) Graded-memory selection")
    ax.legend(frameon=False, loc="center left")

    ax = axes[1, 1]
    scale = data["scaling"]
    for key, color, label in (("power", COLORS[1], "Power law"), ("linear", COLORS[0], "Linear")):
        ax.plot(scale["n"], scale[key + "_depth"], color=color, lw=1.6, label=label + " depth")
        ax.plot(scale["n"], scale[key + "_modules"], color=color, lw=1.5, ls="--",
                label=label + " modules")
    ax.axhline(1, color=COLORS[2], lw=1, ls=":", label=r"Giant SCC ($q_0=0$)")
    ax.set(xlabel="Vertices", ylabel="Modules or SCC depth", title="(d) Growth with system size")
    ax.legend(frameon=False, loc="upper left", ncol=2, handlelength=1.5, columnspacing=1)
    inset = ax.inset_axes([.70, .38, .28, .20], facecolor="white")
    inset.plot(scale["nested_n"], scale["nested_depth"], color="#444444", marker=".", lw=1)
    inset.set(xscale="log", xticks=[3, 27, 243], xticklabels=[3, 27, 243], yticks=[1, 3, 5],
              title=r"Nesting depth $L$")
    inset.title.set_fontsize(8)
    inset.tick_params(labelsize=7)
    inset.minorticks_off()
    for ax in axes.flat:
        ax.title.set_position((0, 1))
        ax.title.set_horizontalalignment("left")
    fig.savefig(path, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def main():
    data = evaluate()
    (ROOT / "experiments/modular_hierarchy_results.json").write_text(
        json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    with tempfile.TemporaryDirectory() as config:
        os.environ.setdefault("MPLCONFIGDIR", config)
        plot(data, ROOT / "paper/figures/modular_hierarchy_phase_transition.pdf")


if __name__ == "__main__":
    main()
