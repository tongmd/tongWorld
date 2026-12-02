#!/usr/bin/env python3
"""Enumerate all six-vertex tournaments and evaluate their exact task laws."""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
import math
import os
import tempfile

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
N_VERTICES = 6
LABELS = ("Pure DAG", "FVS-one cyclic", "Other packing-one", "Excess-cycle")
COLORS = ("#355e96", "#008371", "#a68028", "#b44b58")
DENOMINATOR = 4 * N_VERTICES**6


def cycle_catalog(edges):
    """Canonical cycles, with rotations removed and edge requirements packed."""
    index = {edge: i for i, edge in enumerate(edges)}
    for length in range(3, N_VERTICES + 1):
        for vertices in combinations(range(N_VERTICES), length):
            vertex_mask = sum(1 << v for v in vertices)
            for rest in permutations(vertices[1:]):
                cycle = (vertices[0], *rest)
                forward = backward = 0
                for u, v in zip(cycle, cycle[1:] + cycle[:1]):
                    if u < v:
                        forward |= 1 << index[u, v]
                    else:
                        backward |= 1 << index[v, u]
                yield length, vertex_mask, forward, backward


def scc_depth(world, edges):
    """SCCs from mutual reachability, then longest path in the quotient."""
    reach = [1 << i for i in range(N_VERTICES)]
    for j, (u, v) in enumerate(edges):
        if world & (1 << j):
            reach[u] |= 1 << v
        else:
            reach[v] |= 1 << u
    for k in range(N_VERTICES):
        for u in range(N_VERTICES):
            if reach[u] & (1 << k):
                reach[u] |= reach[k]
    reps = []
    covered = 0
    for u in range(N_VERTICES):
        if covered & (1 << u):
            continue
        reps.append(u)
        covered |= sum(1 << v for v in range(N_VERTICES)
                       if reach[u] & (1 << v) and reach[v] & (1 << u))
    # Between tournament SCCs there is a chain, so each SCC is one level.
    assert sum(bool(reach[u] & (1 << v)) for u, v in permutations(reps, 2)) == (
        len(reps) * (len(reps) - 1) // 2
    )
    return len(reps)


def census():
    edges = tuple(combinations(range(N_VERTICES), 2))
    catalog = tuple(cycle_catalog(edges))
    counts = Counter()
    clamps_by_size = [[sum(1 << v for v in s)
                       for s in combinations(range(N_VERTICES), k)]
                      for k in range(N_VERTICES + 1)]
    for world in range(1 << len(edges)):
        cycles = [(length, mask) for length, mask, ones, zeros in catalog
                  if world & (ones | zeros) == ones]
        triangles = [mask for length, mask in cycles if length == 3]
        pairs = sum(not (a & b) for a, b in combinations(triangles, 2))
        fvs = next(k for k, masks in enumerate(clamps_by_size)
                   if any(all(clamp & t for t in triangles) for clamp in masks))
        depth = scc_depth(world, edges)
        # The chosen parent law has disjoint active cycles. Odd sign parity
        # has probability 1/2, and one clamp per odd cycle is necessary/sufficient.
        # At six vertices the only possible double event is two triangles.
        twice = pairs
        first_moment = 2 * sum(N_VERTICES ** (6 - length) for length, _ in cycles)
        fail_zero = first_moment - twice
        group = 0 if not cycles else 1 if fvs == 1 else 3 if pairs else 2
        counts[group, depth, fvs, fail_zero, twice] += 1
    assert sum(counts.values()) == 32768
    assert sum(c for (g, *_), c in counts.items() if g == 0) == math.factorial(6)
    return counts


def evaluate():
    counts = census()
    rows = np.array([(*key, value) for key, value in sorted(counts.items())])
    group, depth, _, fail0, fail1, count = rows.T
    group_count = np.bincount(group, weights=count).astype(int)

    def failure(budget, memory):
        return np.where(group == 0, memory,
                        (fail0 if budget == 0 else fail1 if budget == 1 else 0)
                        / DENOMINATOR)

    def posterior(budget, memory, episodes, eta=None):
        f = failure(budget, memory)
        if eta is None:
            with np.errstate(divide="ignore", invalid="ignore"):
                log_w = episodes * np.log1p(-f) if episodes else np.zeros_like(f)
            w = count * np.exp(log_w - log_w.max())
        else:
            w = count * np.array([binomial_lower_tail(episodes, p, eta) for p in f])
        return np.bincount(group, weights=w, minlength=4) / w.sum()

    budgets = [0, 1, 2, 3, 4, 5, 6]
    memories = np.linspace(0, 1, 21)
    large_n = 3_000_000
    grid = np.array([[posterior(b, lam, large_n) for b in budgets] for lam in memories])
    # The exact minimum positive double-odd probability in the census.
    delta = int(min(fail1[fail1 > 0])) / DENOMINATOR
    eta = delta / 2
    episodes = np.unique(np.r_[0, np.geomspace(1, large_n, 160).astype(int)])
    strict = np.array([posterior(1, 0.2, int(n)) for n in episodes])
    noisy = np.array([posterior(1, 0.2, int(n), eta) for n in episodes])
    perfect = (failure(1, 0.2) == 0)
    depths = [
        float(np.average(depth[group == 0], weights=count[group == 0])),
        float(np.average(depth[group == 1], weights=count[group == 1])),
        float(np.average(depth[perfect], weights=count[perfect])),
        float(np.average(depth, weights=count)),
    ]
    return {
        "n_vertices": N_VERTICES,
        "task_probability_denominator": DENOMINATOR,
        "classes": LABELS,
        "counts": group_count.tolist(),
        "census_rows": rows.tolist(),
        "census_columns": ["class", "depth", "fvs", "zero_budget_fail_numerator",
                           "one_budget_fail_numerator", "world_count"],
        "phase_diagram": {"budgets": budgets, "memory_weights": memories.tolist(),
                          "episodes": large_n, "mass": grid.tolist()},
        "phase_ii": {"budget": 1, "memory_weight": 0.2, "gap": delta, "eta": eta,
                     "episodes": episodes.tolist(), "strict_mass": strict.tolist(),
                     "noisy_mass": noisy.tolist(),
                     "perfect_worlds": int(count[perfect].sum())},
        "condensation_depth": depths,
        "giant_scc_count": int(count[depth == 1].sum()),
        "block_ratio": {"k": list(range(1, 13)),
                                     "all_blocks": [(4 / 3)**k for k in range(1, 13)],
                                     "at_least_one_cycle": [(4 / 3)**k - 1 for k in range(1, 13)]},
    }


def binomial_lower_tail(n, p, eta):
    k = math.floor(n * eta)
    if p == 0:
        return 1.0
    if p == 1:
        return float(k >= n)
    log_p = math.log1p(-p)
    odds = math.log(p) - log_p
    terms = [n * log_p]
    for i in range(1, k + 1):
        terms.append(terms[-1] + math.log((n - i + 1) / i) + odds)
    pivot = max(terms)
    return math.exp(pivot) * math.fsum(math.exp(t - pivot) for t in terms)


def plot(data, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.colors import ListedColormap

    plt.rcParams.update({"font.size": 10, "pdf.fonttype": 42, "axes.spines.top": False,
                         "axes.spines.right": False, "axes.titleweight": "bold"})
    fig, axes = plt.subplots(2, 2, figsize=(9.4, 6.1), layout="constrained")
    grid = data["phase_diagram"]
    ax = axes[0, 0]
    ax.imshow(np.argmax(grid["mass"], axis=2), origin="lower", aspect="auto",
              extent=(-0.5, 6.5, -0.025, 1.025), cmap=ListedColormap(COLORS),
              vmin=-0.5, vmax=3.5, interpolation="nearest")
    ax.set(xlabel="Guaranteed budget", ylabel="Memory weight", xticks=grid["budgets"],
           yticks=[0, .25, .5, .75, 1])
    ax.set_title("(a) Largest posterior class", loc="left")
    ax = axes[0, 1]
    phase = data["phase_ii"]
    for j, (label, color) in enumerate(zip(LABELS, COLORS)):
        ax.plot(phase["episodes"], np.array(phase["strict_mass"])[:, j], color=color, label=label)
    ax.plot(phase["episodes"], np.array(phase["strict_mass"])[:, 1:3].sum(axis=1),
            color="#30343a", label="All packing-one")
    ax.plot(phase["episodes"], np.array(phase["noisy_mass"])[:, 1:3].sum(axis=1),
            "--", color="#30343a", lw=1.1, label="All packing-one, noisy")
    ax.set(xscale="symlog", xlabel="Episodes", ylabel="Posterior mass", ylim=(-.04, 1.04))
    ax.set_title("(b) One-clamp floor with memory", loc="left")
    ax.legend(frameon=False, fontsize=8, loc="upper left", ncols=2)
    ax = axes[1, 0]
    mass = np.array(grid["mass"])[0]
    ax.stackplot(grid["budgets"], mass.T, colors=COLORS, alpha=.85)
    ax.set(xlabel="Guaranteed budget", ylabel="Posterior mass", xticks=grid["budgets"],
           xlim=(0, 6), ylim=(0, 1))
    ax.set_title("(c) Budget response without memory", loc="left")
    inset = ax.inset_axes([.50, .55, .45, .36], facecolor="white")
    ratio = data["block_ratio"]
    inset.plot(ratio["k"], ratio["all_blocks"], color="#333333")
    inset.set(xlabel="Three-vertex blocks", ylabel="Ratio to DAGs", yscale="log")
    inset.tick_params(labelsize=7)
    inset.xaxis.label.set_size(7)
    inset.yaxis.label.set_size(7)
    ax = axes[1, 1]
    bars = ax.bar(range(4), data["condensation_depth"],
                  color=[COLORS[0], COLORS[1], "#30343a", "#59616c"])
    ax.bar_label(bars, fmt="%.2f", padding=3)
    ax.set(xticks=range(4), xticklabels=["Pure DAG", "FVS-one\ncyclic", "All packing-\none", "Full budget\nprior"],
           ylim=(0, 7), ylabel="Mean SCC condensation depth")
    ax.set_title("(d) Macroscopic order", loc="left")
    fig.savefig(path, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def main():
    data = evaluate()
    (ROOT / "experiments/hierarchical_selection_results.json").write_text(
        json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8"
    )
    with tempfile.TemporaryDirectory() as config:
        os.environ.setdefault("MPLCONFIGDIR", config)
        plot(data, ROOT / "paper/figures/hierarchical_phase_diagram.pdf")


if __name__ == "__main__":
    main()
