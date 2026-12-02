#!/usr/bin/env python3
"""Reproduce finite order-selection experiments from the parent/sign task law."""

import itertools
import json
import math
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction
from functools import cache
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.ticker import PercentFormatter

ROOT = Path(__file__).resolve().parents[1]
SEED = 20261202
Q_ZERO = 0.5
ETA = 0.005
GRAPH_DRAWS = 2048
TASK_DRAWS = 500_000
GRID = np.unique(np.r_[0, np.geomspace(1, 8000, 90).astype(int), 1000, 8000])


def cycle_counts(edge):
    """Count each oriented simple cycle once, grouped by its vertex mask."""
    n = len(edge)
    neighbors = [np.flatnonzero(row).tolist() for row in edge]
    counts = Counter()

    def visit(first, last, mask):
        for nxt in neighbors[last]:
            if nxt == first:
                counts[mask] += 1
            elif nxt > first and not mask & (1 << nxt):
                visit(first, nxt, mask | (1 << nxt))

    for root in range(n):
        visit(root, root, 1 << root)
    return counts


def zero_budget_success(n, counts, odd_sign_probability=Fraction(1, 2)):
    """Inclusion-exclusion over vertex-disjoint realized odd cycles."""
    anchored = defaultdict(list)
    for mask, multiplicity in counts.items():
        anchor = mask & -mask
        anchored[anchor].append(
            (mask, multiplicity * odd_sign_probability / n ** mask.bit_count())
        )

    @cache
    def avoid(mask):
        if not mask:
            return Fraction(1)
        first = mask & -mask
        remainder = avoid(mask ^ first)
        for cycle, weight in anchored.get(first, ()):
            if cycle & mask == cycle:
                remainder -= weight * avoid(mask ^ cycle)
        return remainder

    return avoid((1 << n) - 1)


def tournament_worlds(n):
    pairs = list(itertools.combinations(range(n), 2))
    for orientation in itertools.product((0, 1), repeat=len(pairs)):
        edge = np.zeros((n, n), dtype=bool)
        for bit, (i, j) in zip(orientation, pairs):
            edge[j, i] = bool(bit)
            edge[i, j] = not bit
        yield edge


def likelihood(failure, episodes, eta):
    """Binomial probability of at most floor(eta*N) failures."""
    budget = math.floor(Fraction(str(eta)) * episodes)
    if budget >= episodes:
        return np.ones_like(failure)
    result = np.zeros_like(failure)
    possible = failure < 1
    failure = failure[possible]
    # logaddexp keeps low likelihoods stable even for long runs.
    with np.errstate(divide="ignore"):
        log_failure = np.log(failure)
        log_success = np.log1p(-failure)
        term = episodes * log_success
        total = term.copy()
        for k in range(1, budget + 1):
            term += math.log((episodes - k + 1) / k) + log_failure - log_success
            total = np.logaddexp(total, term)
    result[possible] = np.exp(total)
    return result


def posterior_curve(failure, good, eta, grid=GRID):
    return np.array([good.mean() / likelihood(failure, int(n), eta).mean() for n in grid])


def task_mc(edge, rng, exact):
    """Draw signed parent maps and detect parity by following each parent chain."""
    n = len(edge)
    parents = rng.integers(n, size=(TASK_DRAWS, n))
    signs = rng.integers(2, size=parents.shape, dtype=np.int8)
    zero_budget = rng.random(TASK_DRAWS) < Q_ZERO
    rows = np.arange(TASK_DRAWS)
    live = edge[parents, np.arange(n)]
    bad = np.zeros(TASK_DRAWS, dtype=bool)
    for start in range(n):
        vertex = np.full(TASK_DRAWS, start)
        active = np.ones(TASK_DRAWS, dtype=bool)
        parity = np.zeros(TASK_DRAWS, dtype=np.int8)
        for _ in range(n):
            active &= live[rows, vertex]
            parity ^= signs[rows, vertex]
            vertex = parents[rows, vertex]
            closed = active & (vertex == start)
            bad |= closed & (parity == 1)
            active &= ~closed
    failures = int(np.count_nonzero(bad & zero_budget))
    rate = failures / TASK_DRAWS
    se = math.sqrt(rate * (1 - rate) / TASK_DRAWS)
    assert abs(rate - exact) <= 6 * se
    return dict(edge=edge.astype(int).tolist(), tasks=TASK_DRAWS, failures=failures,
                failure_rate=rate, standard_error=se, exact_failure_rate=exact)


def brute_zero_budget(edge):
    """Independent direct satisfiability check on every signed trial at n=3."""
    n = len(edge)
    states = np.array(list(itertools.product((0, 1), repeat=n)))
    successes = 0
    for trial in itertools.product(itertools.product(range(n), (0, 1)), repeat=n):
        parents, signs = np.array(trial).T
        rhs = np.where(edge[parents, np.arange(n)], states[:, parents] ^ signs, signs)
        successes += bool(np.any(np.all(rhs == states, axis=1)))
    return Fraction(successes, (2 * n) ** n)


def tournament_experiments(rng):
    result = []
    for n in (3, 4, 5, 6):
        groups = defaultdict(Counter)
        sample = None
        maximum = 0
        # n=6 is a direct MC check on the tournament with every edge directed
        # cyclically by distance, breaking diametric ties by vertex label.
        if n == 6:
            edge = np.zeros((n, n), dtype=bool)
            for i, j in itertools.combinations(range(n), 2):
                edge[i, j] = j - i <= n // 2
                edge[j, i] = not edge[i, j]
            exact = 1 - zero_budget_success(n, cycle_counts(edge))
            result.append(dict(vertices=n, monte_carlo=task_mc(edge, rng, Q_ZERO * float(exact))))
            continue
        for edge in tournament_worlds(n):
            counts = cycle_counts(edge)
            success = zero_budget_success(n, counts)
            triangles = sum(v for k, v in counts.items() if k.bit_count() == 3)
            if n == 3:
                assert success == brute_zero_budget(edge)
            if triangles > maximum:
                maximum = triangles
                sample = (edge, Q_ZERO * float(1 - success))
            groups[triangles][success] += 1
        size = 2 ** math.comb(n, 2)
        assert groups[0] == {Fraction(1): math.factorial(n)}
        assert sum(sum(g.values()) for g in groups.values()) == size
        classes = []
        for k, histogram in sorted(groups.items()):
            weights = np.array(list(histogram.values()))
            failure = np.array([Q_ZERO * float(1 - x) for x in histogram])
            survival = np.array([np.average(likelihood(failure, int(t), 0), weights=weights)
                                 for t in GRID])
            classes.append(dict(triangles=k, worlds=int(weights.sum()), survival=survival.tolist(),
                                outcomes=[dict(zero_budget_success=str(x), worlds=c)
                                          for x, c in sorted(histogram.items())]))
        counts = np.array([g["worlds"] for g in classes])
        survival = np.array([g["survival"] for g in classes])
        ordered = math.factorial(n)
        posterior = ordered / (counts @ survival)
        gap = Q_ZERO / (8 * n ** 3)
        lower = ordered / (ordered + (size - ordered) * np.exp(GRID * np.log1p(-gap)))
        assert np.all(posterior >= lower - 2e-15)
        result.append(dict(vertices=n, worlds=size, ordered=ordered, groups=classes,
                           posterior=posterior.tolist(), lower_bound=lower.tolist(),
                           monte_carlo=task_mc(sample[0], rng, sample[1]) if n > 3 else None))
    return result


def sparse_experiments(rng):
    result = []
    for n in (6, 8):
        for density in (0.1, 0.2, 0.3):
            good, exact_failure, all_copy_failure = [], [], []
            for _ in range(GRAPH_DRAWS):
                edge = rng.random((n, n)) < density
                np.fill_diagonal(edge, False)
                counts = cycle_counts(edge)
                good.append(not counts)
                exact_failure.append(Fraction(Q_ZERO) * (1 - zero_budget_success(n, counts)))
                all_copy_failure.append(Q_ZERO * float(
                    1 - zero_budget_success(n, counts, odd_sign_probability=Fraction(0))))
            good, failure = np.array(good), np.array(exact_failure, dtype=float)
            assert np.array_equal(good, failure == 0)
            exact = posterior_curve(failure, good, 0)
            noisy = posterior_curve(failure, good, ETA)
            # Lemma: clamping all vertices succeeds irrespective of the sampled equations.
            # With all-copy rules no sign assignment is odd, so the same recurrence gives
            # zero repair even at budget zero.
            full_budget = posterior_curve(np.zeros_like(failure), good, ETA)
            all_copy = posterior_curve(np.array(all_copy_failure), good, ETA)
            assert np.all(full_budget == good.mean()) and np.all(all_copy == good.mean())
            assert np.all(noisy <= exact + 2e-15)
            # The LLN gives acceptance one below eta and zero above it.
            # For exact equality with interior eta, the binomial CLT gives 1/2.
            tolerance = Fraction(str(ETA))
            asymptotic_evidence = sum(p < tolerance for p in exact_failure)
            asymptotic_evidence += 0.5 * sum(p == tolerance for p in exact_failure)
            empirical_gap = min(p for p in exact_failure if p > 0)
            certified_eta = empirical_gap / 2
            certified_grid = np.unique(np.r_[
                GRID, np.geomspace(8000, float(30 / empirical_gap), 60).astype(int)])
            strict_long = posterior_curve(failure, good, 0, certified_grid)
            noisy_long = posterior_curve(failure, good, certified_eta, certified_grid)
            assert np.all(noisy_long <= strict_long + 2e-15) and noisy_long[-1] > 0.999
            certified = dict(gap=str(empirical_gap), eta=str(certified_eta),
                             episode_grid=certified_grid.tolist(),
                             exact=strict_long.tolist(), noisy=noisy_long.tolist())
            result.append(dict(vertices=n, density=density, sampled_worlds=GRAPH_DRAWS,
                               dag_worlds=int(good.sum()), prior_dag_mass=float(good.mean()),
                               prior_dag_standard_error=float(
                                   np.sqrt(good.mean() * (1 - good.mean()) / GRAPH_DRAWS)),
                               failure_histogram=[dict(failure_rate=p, worlds=c)
                                                  for p, c in sorted(Counter(failure.tolist()).items())],
                               exact=exact.tolist(), noisy=noisy.tolist(),
                               noisy_limit=float(good.sum() / asymptotic_evidence),
                               below_gap=certified,
                               full_budget=full_budget.tolist(),
                               constant_solution=all_copy.tolist()))
    return result


def plot(result):
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9, "pdf.fonttype": 42,
                         "axes.spines.top": False, "axes.spines.right": False})
    fig, axes = plt.subplots(2, 2, figsize=(8.5, 7.1), layout="constrained")
    colors = ["#20649a", "#ad5614", "#297653"]
    a, b, c, d = axes.flat
    for row, color in zip(result["tournaments"], colors):
        a.plot(GRID, row["posterior"], color=color, label=f'n = {row["vertices"]}')
        a.plot(GRID, row["lower_bound"], "--", color=color)
    a.set(title="a   Tournament posterior", ylabel="Ordered posterior mass")
    legend = dict(loc="upper center", bbox_to_anchor=(0.5, -0.24), frameon=False)
    a.legend(ncol=3, **legend)
    for g in result["tournaments"][2]["groups"][1:]:
        b.plot(GRID, g["survival"], label=str(g["triangles"]))
    b.set(title="b   Cyclic tournament survival (n = 5)", ylabel="Mean acceptance likelihood")
    b.legend(title="Directed triangles", ncol=5, **legend)
    for ax, n, panel in [(c, 6, "c"), (d, 8, "d")]:
        for row, color in zip((x for x in result["sparse"] if x["vertices"] == n), colors):
            ax.plot(GRID, row["exact"], color=color, label=f'{row["density"]:.1f}')
            ax.plot(GRID, row["noisy"], "--", color=color)
            ax.axhline(row["prior_dag_mass"], color=color, linestyle=":", alpha=0.55)
        ax.set(title=f"{panel}   Sparse directed graphs (n = {n})", ylabel="DAG posterior mass")
        ax.legend(title="Edge probability", ncol=3, **legend)
    for ax in axes.flat:
        ax.set(xlabel="Independent tasks N", ylim=(-0.025, 1.025), xscale="symlog", xlim=(0, 9600))
        ax.yaxis.set_major_formatter(PercentFormatter(xmax=1))
        ax.grid(axis="y", color="#dedede", linewidth=0.6)
        ax.set_axisbelow(True)
    path = ROOT / "paper/figures/order_selection_experiments.pdf"
    metadata = {"CreationDate": datetime(2000, 1, 1, tzinfo=timezone.utc)}
    fig2, axes2 = plt.subplots(1, 2, figsize=(8.5, 3.0), layout="constrained")
    for ax, n in zip(axes2, (6, 8)):
        for row, color in zip((x for x in result["sparse"] if x["vertices"] == n), colors):
            curve = row["below_gap"]
            x = np.array(curve["episode_grid"])
            for mode, style in (("exact", "-"), ("noisy", "--")):
                deficit = np.maximum(1 - np.array(curve[mode]), 1e-12)
                ax.plot(x, deficit, style, color=color,
                        label=f'{row["density"]:.1f}' if mode == "exact" else None)
        ax.set(title=f"Below-gap tolerance (n = {n})", xlabel="Independent tasks N",
               ylabel="DAG posterior deficit", xscale="symlog", yscale="log",
               ylim=(6e-13, 1.3), xlim=(0, None))
        ax.grid(axis="y", color="#dedede", linewidth=0.6)
        ax.legend(title="Edge probability", frameon=False)
    with PdfPages(path, metadata=metadata) as pdf:
        pdf.savefig(fig)
        pdf.savefig(fig2)
    plt.close(fig)
    plt.close(fig2)


def main():
    rng = np.random.default_rng(SEED)
    result = dict(seed=SEED, zero_budget_mass=Q_ZERO, noise_tolerance=ETA,
                  episode_grid=GRID.tolist(), tournaments=tournament_experiments(rng),
                  sparse=sparse_experiments(rng))
    out = ROOT / "experiments/order_selection_results.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    plot(result)
    ix = result["episode_grid"].index(1000)
    for row in result["tournaments"]:
        if "posterior" in row:
            print(f'Tournament n={row["vertices"]}: {row["ordered"]}/{row["worlds"]} ordered, '
                  f'N=1000 posterior={row["posterior"][ix]:.6f}, bound={row["lower_bound"][ix]:.6f}')
        if mc := row["monte_carlo"]:
            print(f'  MC {mc["failures"]}/{mc["tasks"]}, rate={mc["failure_rate"]:.6f}, '
                  f'SE={mc["standard_error"]:.6f}, exact={mc["exact_failure_rate"]:.6f}')
    for row in result["sparse"]:
        print(f'Sparse n={row["vertices"]}, density={row["density"]}: '
              f'{row["dag_worlds"]}/{row["sampled_worlds"]} DAGs, '
              f'N=8000 exact={row["exact"][-1]:.6f}, noisy={row["noisy"][-1]:.6f}')


if __name__ == "__main__":
    main()
