#!/usr/bin/env python3
"""Generate the crystallization data and five vector figures from the task laws."""

from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, exp, expm1, factorial, log, log1p, sqrt
import json
import os
from pathlib import Path
import tempfile

if "MPLCONFIGDIR" not in os.environ:
    os.environ["MPLCONFIGDIR"] = str(Path(tempfile.gettempdir()) / "tongworld-mpl")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from run_modular_hierarchy_experiments import (
    ROOT, evaluate as modular_census, strongly_connected_components,
)
from run_order_selection_experiments import cycle_counts

SEED = 20261203
COLORS = ("#0072B2", "#009E73", "#D55E00", "#825480", "#777777")
FIGURES = ROOT / "paper/figures"


def logistic(x):
    return exp(-float(np.logaddexp(0, -x)))


def hard_trimers():
    fugacity = [Fraction(str(round(float(z), 12))) for z in np.logspace(-3, 3, 121)]
    sizes = (12, 30, 60, 120)
    coefficients = {n: [comb(n - 2*m, m) for m in range(n//3 + 1)] for n in sizes}
    rows = []
    for z in fugacity:
        lo, hi = 1.0, 1.0 + float(z)**(1/3)
        for _ in range(60):
            mid = (lo + hi) / 2
            if mid**2 * (mid - 1) < z:
                lo = mid
            else:
                hi = mid
        r = (lo + hi) / 2
        individual = {}
        for n, counts in coefficients.items():
            weights = [c*z**m for m, c in enumerate(counts)]
            density = sum(m*w for m, w in enumerate(weights)) / (n * sum(weights))
            zprev = [Fraction(1)] * 3
            for _ in range(3, n + 1):
                zprev = [zprev[1], zprev[2], zprev[2] + z*zprev[0]]
            assert sum(weights) == zprev[-1]
            individual[n] = [float(density), float(1 - 2*density)]
        density = (r - 1) / (3*r - 2)
        rows.append({"z": float(z), "root": r, "limit": [density, 1 - 2*density],
                     "finite": individual})
    return rows


def two_phase():
    rows = []
    for n in (6, 12, 24, 48, 96):
        critical = Fraction(1, 2*n**3)
        for multiple in (2, 4, 10):
            episodes = multiple*n**3
            for factor in range(17):
                lam = critical * Fraction(factor, 8)
                # Stable evaluation of unnormalised class masses.
                dag = log(factorial(n)) + episodes*log1p(-float(lam))
                trimer = log((n-2)*factorial(n)//3) + episodes*log1p(-float(critical))
                mass = exp(trimer - float(np.logaddexp(dag, trimer)))
                x = log((n - 2)/3) + episodes*(log1p(-float(critical)) - log1p(-float(lam)))
                assert abs(mass - logistic(x)) < 1e-12
                rows.append([n, episodes, float(lam), x, mass])
    return rows


def critical_census(n):
    """Exact rational failure histogram and integer score-identity audit."""
    if not 4 <= n <= 6:
        raise ValueError("The critical-window census supports 4 to 6 vertices")
    pairs = tuple(combinations(range(n), 2))
    indices = {edge: index for index, edge in enumerate(pairs)}
    catalog = []
    for length in range(3, n + 1):
        for vertices in combinations(range(n), length):
            for rest in permutations(vertices[1:]):
                cycle = (vertices[0], *rest)
                mask = sum(1 << v for v in vertices)
                forward = backward = 0
                for u, v in zip(cycle, cycle[1:] + cycle[:1]):
                    if u < v:
                        forward |= 1 << indices[u, v]
                    else:
                        backward |= 1 << indices[v, u]
                catalog.append((length, mask, forward, backward))

    counts = Counter()
    minimum = None
    maximum = max_strong = Fraction(0)
    strong_count = 0
    denominator = 4 * n**n
    for world in range(1 << len(pairs)):
        cycles = [(length, mask) for length, mask, forward, backward in catalog
                  if world & (forward | backward) == forward]
        triangles = [mask for length, mask in cycles if length == 3]
        disjoint_pairs = sum(not (a & b) for a, b in combinations(triangles, 2))
        failure = 2 * sum(n**(n - length) for length, _ in cycles) - disjoint_pairs
        nonmodular = disjoint_pairs != comb(len(triangles), 2)

        edges = {pair if world & (1 << i) else pair[::-1] for i, pair in enumerate(pairs)}
        blocks = strongly_connected_components(n, edges)
        assert nonmodular == any(len(block) >= 4 for block in blocks)
        modules = sum(len(block) == 3 for block in blocks)
        assert modules == (0 if nonmodular else len(triangles))
        counts["nonmodular" if nonmodular else modules, failure] += 1
        degree = Counter(u for u, _ in edges)
        order = sorted(range(n), key=degree.__getitem__)
        scores = [degree[v] for v in order]
        backward = [(i, j) for i, j in pairs if (order[i], order[j]) in edges]
        span = sum(j - i for i, j in backward)
        excess = [sum(scores[:k]) - comb(k, 2) for k in range(1, n)]
        assert excess == [sum(i < k <= j for i, j in backward) for k in range(1, n)]
        assert span == sum(excess)
        triangle_count = len(triangles)
        assert triangle_count == comb(n, 3) - sum(comb(d, 2) for d in scores)
        gap = 2 * triangle_count - span
        assert gap == sum(excess[k-1] * (scores[k] - scores[k-1]) for k in range(1, n)) >= 0
        minimum = gap if minimum is None else min(minimum, gap)
        if triangle_count:
            maximum = max(maximum, Fraction(span, triangle_count))
        assert all(excess) == (len(blocks) == 1)
        if len(blocks) == 1:
            strong_count += 1
            max_strong = max(max_strong, Fraction(span, triangle_count))
    assert sum(counts.values()) == 1 << len(pairs)
    for m in range(n//3 + 1):
        assert sum(count for (group, _), count in counts.items() if group == m) == (
            factorial(n) * comb(n - 2*m, m) // 3**m)
    return counts, denominator, {"orientations": sum(counts.values()),
                                 "strongly_connected": strong_count,
                                 "min_twice_triangles_minus_span": minimum,
                                 "max_span_per_triangle": str(maximum),
                                 "max_span_per_triangle_strong": str(max_strong)}


def exact_critical_window(tournament):
    censuses = {n: critical_census(n) for n in (4, 5, 6)}
    assert censuses[6][2]["max_span_per_triangle_strong"] == "13/8"
    assert censuses[5][2]["max_span_per_triangle_strong"] == "2"
    assert censuses[6][1] == tournament["denominator"]
    earlier = Counter()
    for group, _, _, failure, _, _, count in tournament["census_rows"]:
        earlier[group if group < 3 else "nonmodular", failure] += count
    assert earlier == censuses[6][0]
    rows = []
    for step in range(-40, 61):
        t = step / 20
        mu = exp(-t) / 3
        full, modular = {}, {}
        for n, (counts, denominator, _) in censuses.items():
            episodes = max(0, round(2 * n**3 * (log(n) + t)))
            masses = Counter()
            for (group, failure), count in counts.items():
                masses[group] += count * (denominator - failure)**episodes
            total = sum(masses.values())
            full[n] = {"episodes": episodes, "nonmodular": masses["nonmodular"] / total,
                       "modules": [masses[m] / total for m in range(3)]}
        for n in (6, 12, 24, 48, 120):
            episodes = max(0, round(2 * n**3 * (log(n) + t)))
            z = exp(episodes * log1p(-1 / (2 * n**3))) / 3
            weights = [comb(n - 2*m, m) * z**m for m in range(n//3 + 1)]
            modular[n] = {"episodes": episodes, "dag": 1 / sum(weights)}
        rows.append({"t": t, "poisson": [exp(-mu) * mu**m / factorial(m) for m in range(3)],
                     "full": full, "modular": modular})
    return {"episode_rule": "max(0, round(2*n**3*(log(n)+t)))",
            "census": {n: audit for n, (_, _, audit) in censuses.items()}, "rows": rows}


@cache
def group_cycle_census(n):
    """Count cycle signatures, and classify their orientations by SCC and degrees."""
    if not 4 <= n <= 6:
        raise ValueError("The group cycle census supports 4 to 6 vertices")
    pairs = tuple(combinations(range(n), 2))
    edge_index = {edge: i for i, edge in enumerate(pairs)}
    catalog = []
    for length in range(3, n + 1):
        for vertices in combinations(range(n), length):
            for tail in permutations(vertices[1:]):
                cycle = (vertices[0], *tail)
                forward = backward = 0
                for u, v in zip(cycle, cycle[1:] + cycle[:1]):
                    if u < v:
                        forward |= 1 << edge_index[u, v]
                    else:
                        backward |= 1 << edge_index[v, u]
                catalog.append((length, sum(1 << v for v in cycle), forward, backward))

    census = Counter()
    near_regular_strong = Counter()
    for world in range(1 << len(pairs)):
        counts = Counter(length for length, _, forward, backward in catalog
                         if world & (forward | backward) == forward)
        triangles = [mask for length, mask, forward, backward in catalog
                     if length == 3 and world & (forward | backward) == forward]
        disjoint = sum(not (a & b) for a, b in combinations(triangles, 2))
        signature = tuple(counts[length] for length in range(3, n + 1)) + (disjoint,)
        census[signature] += 1
        edges = {pair if world & (1 << i) else pair[::-1] for i, pair in enumerate(pairs)}
        degree = Counter(u for u, _ in edges)
        degrees = [degree[v] for v in range(n)]
        if max(degrees) - min(degrees) <= 1 and len(strongly_connected_components(n, edges)) == 1:
            near_regular_strong[signature] += 1
    assert sum(census.values()) == 1 << len(pairs)
    assert census[(0,) * (n - 1)] == factorial(n)
    assert census[(1,) + (0,) * (n - 2)] == factorial(n) * (n - 2) // 3
    return census, near_regular_strong


def supercritical_census():
    """Certify the upper envelope for every B > 1 using exact rational comparisons."""
    result = {}
    for n in (4, 5, 6):
        census, near_regular_strong = group_cycle_census(n)
        coefficients = Counter()
        classified = Counter()
        for signature, count in census.items():
            key = (sum(c * n**(n - length) for length, c in enumerate(signature[:-1], 3)),
                   signature[-1])
            coefficients[key] += count
            classified[key] += near_regular_strong[signature]
        # With d = B - 1 > 0, maximizing 1 + (a*d + b*d²)/n^n
        # is equivalent to maximizing the line a + b*d.
        near = max(coefficients)
        far = max(coefficients, key=lambda key: (key[1], key[0]))
        winners = (near,) if near == far else (near, far)
        crossing = None
        if near != far:
            crossing = Fraction(near[0] - far[0], far[1] - near[1])
            assert crossing > 0
            height = near[0] + near[1] * crossing
            # Endpoint domination on each linear segment. At infinity compare slopes.
            assert all(a + b * crossing < height
                       for a, b in coefficients if (a, b) not in winners)
            assert 1 + crossing == Fraction(13, 2)
            assert winners == ((2212, 2), (2201, 4))
        assert [coefficients[key] for key in winners] == {4: [24], 5: [24], 6: [720, 240]}[n]
        assert all(classified[key] == coefficients[key] for key in winners)
        result[n] = {
            "tournaments": sum(coefficients.values()),
            "score_denominator": n**n,
            "winners_by_increasing_B": [
                {"linear": a, "quadratic": b, "signed_failure_numerator": 2*a-b,
                 "depth": 1, "near_regular": True,
                 "tournaments": coefficients[a, b]} for a, b in winners],
            "B_switch": None if crossing is None else str(1 + crossing),
            "Z2_alpha_switch": None if crossing is None else 1 + log(1 + crossing, 2),
        }
    return result


def critical_divergence(thresholds):
    result = {}
    expected = {"Z2": {2: Fraction(1)}, "Z4": {4: Fraction(1)},
                "S4": {2: Fraction(1, 2), 4: Fraction(1, 6)}}
    for label, model in thresholds.items():
        histogram = model["fixed_point_histogram"]
        order = sum(histogram.values())
        coefficients = {k: Fraction(count * k, order) for k, count in histogram.items() if k > 1}
        assert coefficients == expected[label]
        amplitude = sum(float(c) * log(k) for k, c in coefficients.items())
        rows = []
        for step in range(61):
            delta = 10**(-3 + step / 20)
            kappa_eff = -sum(float(c) * expm1(-delta * log(k)) for k, c in coefficients.items())
            rows.append({"delta": delta, "exact": 1 / kappa_eff,
                         "asymptotic": 1 / (delta * amplitude)})
        slope = log(rows[1]["exact"] / rows[0]["exact"]) / log(rows[1]["delta"] / rows[0]["delta"])
        assert abs(slope + 1) < .001
        result[label] = {"log_coefficients": {k: str(c) for k, c in coefficients.items()},
                         "amplitude": amplitude, "first_interval_log_slope": slope, "rows": rows}
    return result


def observer_and_group_experiments():
    n, episodes = 6, 1000
    census, _ = group_cycle_census(n)
    models = {
        "Z2": Counter({0: 1, 2: 1}),
        "Z4": Counter({0: 3, 4: 1}),
        "S4": Counter(sum(i == x for i, x in enumerate(p)) for p in permutations(range(4))),
    }

    def scores(d):
        # Expand the product of (1 + d * cycle-active indicator). On six
        # vertices, only two disjoint triangles can contribute a quadratic term.
        return [1 + sum(c * d / n**length for length, c in enumerate(row[:4], 3))
                + row[4] * d**2 / n**6 for row in census]

    def dag_mass(log_scores, count):
        logs = [log(multiplicity) + count * score
                for score, multiplicity in zip(log_scores, census.values())]
        return exp(log(factorial(n)) - float(np.logaddexp.reduce(logs)))

    measures, thresholds, windows, unified = {}, {}, {}, {}
    for label, histogram in models.items():
        order = sum(histogram.values())
        assert sum(k * count for k, count in histogram.items()) == order
        kappa = Fraction(histogram[0], order)
        threshold = kappa / n**3
        thresholds[label] = {"fixed_point_histogram": dict(sorted(histogram.items())),
                             "kappa": str(kappa), "lambda_c": str(threshold),
                             "lambda_c_decimal": float(threshold)}
        rows = []
        assert all(value > 0 for value in scores(-kappa))
        for step in range(101):
            alpha = step / 50
            d = (sum(count * k**alpha for k, count in histogram.items() if k) / order - 1
                 if step not in (0, 50) else (-kappa if step == 0 else 0))
            two_dag = logistic(-log(4/3) - episodes * log1p(float(d / n**3)))
            full_dag = dag_mass([log(score) for score in scores(d)], episodes)
            if step == 50:
                two_dag, full_dag = 3/7, factorial(n) / sum(census.values())
            rows.append({"alpha": alpha, "cycle_measure_factor": float(1+d),
                         "two_class_dag": two_dag, "two_class_single_trimer": 1-two_dag,
                         "full_dag": full_dag, "full_cyclic": 1-full_dag})
        assert rows[0]["full_dag"] > rows[50]["full_dag"] > rows[-1]["full_dag"]
        measures[label] = rows
        log_scores = [log(float(score)) for score in scores(-kappa)]
        rows = []
        for step in range(-35, 61):
            target = step / 20
            count = int((log(n) + target) / float(threshold))
            t = float(threshold * count) - log(n)
            rows.append({"t": t, "episodes": count, "full_dag": dag_mass(log_scores, count),
                         "poisson_dag": exp(-exp(-t)/3)})
        windows[label] = rows
        unified[label] = {"0": rows}
        for alpha in (.5, .8):
            effective = -sum(count * k * expm1((alpha - 1) * log(k))
                             for k, count in histogram.items() if k) / order
            p = effective / n**3
            log_scores = [log(score) for score in scores(-effective)]
            alpha_rows = []
            for step in range(-35, 61):
                count = int((log(n) + step / 20) / p)
                t = p * count - log(n)
                alpha_rows.append({"t": t, "episodes": count, "full_dag": dag_mass(log_scores, count),
                                   "poisson_dag": exp(-exp(-t) / 3)})
            unified[label][str(alpha)] = alpha_rows
    assert round(100 * measures["Z2"][0]["two_class_dag"], 2) == 88.39
    alphabet = []
    previous, derangement = 1, 0
    for q in range(2, 21):
        previous, derangement = derangement, (q - 1) * (previous + derangement)
        alphabet.append({"q": q, "cyclic_kappa": str(Fraction(q-1, q)),
                         "symmetric_kappa": str(Fraction(derangement, factorial(q)))})
    return (
        {"n": n, "episodes": episodes, "tournaments": sum(census.values()), "models": measures},
        {"n": n, "alphabet": alphabet, "thresholds": thresholds, "windows": windows,
         "unified_windows": unified,
         "cycle_census_columns": ["length_3", "length_4", "length_5", "length_6",
                                  "disjoint_triangle_pairs", "tournaments"],
         "cycle_census": [(*key, count) for key, count in sorted(census.items())]},
    )


def tournament_failures(edge, rng, draws):
    """Sample independent signed parent maps for one fixed tournament."""
    n = len(edge)
    vertices = np.arange(n)
    candidate = rng.integers(n, size=(draws, n))
    parent = np.where(edge[candidate, vertices], candidate, n)
    signs = rng.integers(2, size=parent.shape, dtype=np.int8)
    parent = np.column_stack((parent, np.full(draws, n)))
    signs = np.column_stack((signs, np.zeros(draws, dtype=np.int8)))
    trial = np.arange(draws)[:, None]
    current = np.broadcast_to(vertices, (draws, n)).copy()
    odd = np.zeros_like(current, dtype=np.int8)
    fails = np.zeros(draws, dtype=bool)
    active = np.ones_like(current, dtype=bool)
    for _ in range(n):
        odd ^= signs[trial, current]
        current = parent[trial, current]
        returns = current == vertices
        fails |= np.any(active & returns & (odd == 1), axis=1)
        active &= ~returns & (current != n)
        if not active.any():
            break
    return int(fails.sum())


def melting(rng):
    rows = []
    graph_count, tasks = 64, 4096
    grid = np.linspace(0, 16, 129)
    for n in (8, 12, 16, 20, 24):
        pairs = np.triu_indices(n, 1)
        failures = []
        for _ in range(graph_count):
            edge = np.zeros((n, n), dtype=bool)
            edge[pairs] = rng.integers(2, size=len(pairs[0]))
            edge.T[pairs] = ~edge[pairs]
            failures.append(tournament_failures(edge, rng, tasks))
        rates = np.array(failures) / tasks
        rates_uncertainty = rates.std(ddof=1) / sqrt(graph_count)
        median = float(np.median(rates))
        log_entropy = comb(n, 2)*log(2) - log(factorial(n))
        crossing = log_entropy / (-n*n*log1p(-median))
        rows.append({"n": n, "graphs": graph_count, "tasks_per_graph": tasks,
                     "failures": failures, "mean_failure": float(rates.mean()),
                     "cluster_standard_error": float(rates_uncertainty),
                     "median_failure": median, "typical_crossing_N_over_n2": crossing,
                     "N_over_n2": grid.tolist(),
                     "typical_proxy": [logistic(log_entropy + x*n*n*log1p(-median))
                                       for x in grid]})
    return rows


def shift_rings():
    rows = []
    for q in range(2, 6):
        frustration = Fraction(q-1, q)
        for length in range(1, 7):
            frustrated = sum(sum(b) % q != 0 for b in product(range(q), repeat=length))
            assert Fraction(frustrated, q**length) == frustration
            rows.append([q, length, frustrated, q**length])
    return rows


def fixed_point_count(inputs, rule_masks, states):
    matches = np.ones(len(states), dtype=bool)
    for v, parents in enumerate(inputs):
        address = sum((states[:, p] << k for k, p in enumerate(parents)),
                      np.zeros(len(states), dtype=np.uint16))
        matches &= (rule_masks[v] >> address) & 1 == states[:, v]
    return int(matches.sum())


def kauffman(rng):
    draws = 1000
    rows = []
    for n in (6, 8, 10):
        states = (np.arange(2**n, dtype=np.uint16)[:, None] >> np.arange(n, dtype=np.uint16)) & 1
        for architecture in ("DAG", "Block DAG", "Random cyclic"):
            histogram = Counter()
            for _ in range(draws):
                inputs = []
                for v in range(n):
                    if architecture == "DAG":
                        pool = list(range(v))
                    elif architecture == "Block DAG":
                        pool = list(range(2*(v//2)))
                        pool = [u for u in pool if u != v ^ 1]
                    else:
                        pool = [u for u in range(n) if v != u]
                    if architecture == "Block DAG":
                        parents = [v ^ 1]
                        if pool:
                            parents.append(int(rng.choice(pool)))
                    else:
                        parents = rng.choice(pool, size=min(2, len(pool)), replace=False).tolist()
                    inputs.append(parents)
                rules = [int(rng.integers(1 << (1 << len(p)))) for p in inputs]
                histogram[fixed_point_count(inputs, rules, states)] += 1
            p = 1 - histogram[0]/draws
            memory = sum(count*np.log2(f) for f, count in histogram.items() if f) / (draws*p)
            memory_se = sqrt(sum(c*(np.log2(f) - memory)**2 for f, c in histogram.items() if f)
                             / (draws*p*(draws*p - 1)))
            rows.append({"n": n, "architecture": architecture, "draws": draws,
                         "histogram": dict(sorted(histogram.items())), "consistency": p,
                         "consistency_se": sqrt(p*(1-p)/draws), "conditional_memory": memory,
                         "conditional_memory_se": memory_se})
    return rows


@cache
def dag_counts(n):
    """Count labelled DAGs by edge count by inclusion–exclusion over sources."""
    if n == 0:
        return (1,)
    counts = [0] * (comb(n, 2) + 1)
    for s in range(1, n + 1):
        multiplicity = (-1)**(s+1)*comb(n, s)
        for internal, number in enumerate(dag_counts(n-s)):
            for edges in range(s*(n-s)+1):
                counts[internal+edges] += multiplicity*number*comb(s*(n-s), edges)
    return tuple(counts)


def normalize_sparse(n, odds):
    dags = dag_counts(n)
    return sum((comb(n*(n-1), e) - (dags[e] if e < len(dags) else 0))*odds**e
               for e in range(2, n*(n-1)+1))


def sparse():
    curves = []
    costs = np.linspace(0, 12, 97)
    for n in (6, 8):
        for p in (Fraction(1, 10), Fraction(1, 4)):
            odds = p/(1-p)
            sweeps = []
            for cost in costs:
                effective = odds*Fraction(str(exp(-cost)))
                sweeps.append(float(comb(n, 2)*effective**2/normalize_sparse(n, effective)))
            base = comb(n, 2)*odds**2/normalize_sparse(n, odds)
            assert float(base) == sweeps[0]
            curves.append({"n": n, "p": str(p), "cost": costs.tolist(),
                           "latch_mass": sweeps, "gamma_zero": str(base)})
    escape = []
    for length in range(2, 9):
        edge = np.zeros((8, 8), dtype=bool)
        for u in range(length):
            edge[u, (u+1) % length] = True
        assert sum(cycle_counts(edge).values()) == 1
        escape.append([length, str(Fraction(1, 2*8**length))])
    return {"curves": curves, "escape": escape}


def hierarchy():
    rows = []
    for levels in (3, 5):
        n = 3**levels
        edges = set()
        decorated = set()
        old = {frozenset([v]) for v in range(n)}
        scales = []
        for ell in range(levels):
            width = 3**ell
            count = n//width
            coarse = {(u, u//3*3 + (u+1)%3) for u in range(count)}
            edges |= {(u*width, v*width) for u, v in coarse}
            labels = {u: j for j, group in enumerate(sorted(old, key=min)) for u in group}
            quotient = {(labels[u], labels[v]) for u, v in edges if labels[u] != labels[v]}
            assert quotient == coarse and all((v, u) not in quotient for u, v in quotient)
            reverse = {(u+1, u) for u in range(0, count, 3)}
            decorated |= edges | {(u*width, v*width) for u, v in reverse}
            decorated_quotient = {(labels[u], labels[v]) for u, v in decorated
                                  if labels[u] != labels[v]}
            assert decorated_quotient == coarse | reverse
            old = strongly_connected_components(n, edges)
            assert old == strongly_connected_components(n, decorated)
            assert all(len(component) == 3*width for component in old)
            assert len(old) == count//3
            scales.append({"scale": ell, "quotient_size": count, "scc_size": 3*width,
                           "scc_count": len(old), "reciprocal_pairs": 0,
                           "coarse_edges": len(coarse), "optional_reverse_edges": len(reverse)})
        rows.append({"n": n, "scales": scales})
    costs = np.linspace(0, 8, 65)
    # Every optional reverse edge contributes at exactly one scale. It is
    # hidden by contraction at all slower thresholds.
    curves = [[(1 + exp(-cost))**(-layer["optional_reverse_edges"]) for cost in costs]
              for layer in rows[0]["scales"]]
    return {"sizes": rows, "cost": costs.tolist(), "scale_mass": curves,
            "joint_mass": np.prod(curves, axis=0).tolist()}


def figure(rows=2, cols=2):
    return plt.subplots(rows, cols, figsize=(7.25, 5.25 if rows == 2 else 2.9),
                        layout="constrained")


def panel(ax, letter, title, x="", y=""):
    ax.set_title(f"{letter}   {title}", loc="left", fontsize=9, fontweight="semibold")
    ax.set(xlabel=x, ylabel=y)


def save(fig, name):
    stamp = datetime(2000, 1, 1, tzinfo=timezone.utc)
    fig.savefig(FIGURES / name, metadata={"CreationDate": stamp, "ModDate": stamp})
    plt.close(fig)


def plot_mechanism(data):
    fig, ((a, b), (c, d)) = figure()
    base = data["tournament"]
    thresholds = [float(Fraction(t["critical"])) for t in base["phase"]]
    panel(a, "a", "Budget and memory", "Memory weight $\\lambda$", "Budget floor $b_0$")
    for i in range(3):
        a.barh(i, thresholds[0] if not i else 0, height=0.96, color=COLORS[0], alpha=.27)
        start = thresholds[0] if not i else 0
        a.barh(i, .008-start, left=start, height=.96, color=COLORS[min(i+1, 3)], alpha=.27)
    a.vlines(thresholds[0], -.48, .48, color=COLORS[0], lw=1)
    a.vlines(thresholds[1], -.48, .48, color=COLORS[2], lw=1, ls="--")
    for i, label in enumerate(("One trimer", "Packing one", "All cyclic")):
        a.text(.0078, i, label, ha="right", va="center", fontsize=7)
    a.text(.00025, 0, "DAG", va="center", fontsize=7)
    a.set(yticks=range(3), yticklabels=["0", "1", "≥2"], xlim=(0, .008))
    panel(b, "b", "Complete tournament census", "SCC depth $D$", "Zero-budget failure")
    for g, depth, _, fail, _, _, count in base["census_rows"]:
        b.scatter(depth, fail/base["denominator"], s=3+2*sqrt(count),
                  color=COLORS[g], alpha=.45, linewidth=0)
    b.set_xticks([1, 2, 3, 4, 6])
    panel(c, "c", "Memory staircase", "Successful episodes $N$", "Target posterior mass")
    for target in base["graded"]:
        m = target["m"]
        c.semilogx(base["graded_episodes"][1:], target["target_mass"][1:],
                   color=COLORS[m], label=f"$m^*={m}$")
    c.legend(loc="lower right")
    panel(d, "d", "Loss of rigidity at zero task weight", "Selected example", "SCC depth $D$")
    d.bar([0, 1, 2], data["rigidity_depths"], color=[COLORS[4], COLORS[1], COLORS[2]])
    d.set(xticks=[0, 1, 2], xticklabels=["$q_0=0$\nGiant SCC", "$q_0>0$\nOne trimer",
                                       "$q_0=1$\nTwo trimers"], ylim=(0, 5))
    save(fig, "fig1_crystallization_mechanism.pdf")


def plot_statmech(data):
    fig, ((a, b), (c, d)) = figure()
    panel(a, "a", "Hard-trimer equation of state", "Fugacity $z$", "Density or depth")
    rows = data["hard_trimer"]
    z = [r["z"] for r in rows]
    for j, name in enumerate(("$\\rho$", "$\\bar D$")):
        for n in (12, 30, 60, 120):
            a.semilogx(z, [r["finite"][n][j] for r in rows], color=COLORS[j], alpha=.22, lw=.6)
        a.semilogx(z, [r["limit"][j] for r in rows], color=COLORS[j], label=name)
    a.legend()
    panel(b, "b", "Exact two-class collapse", "Scaling variable $x$", "Trimer posterior mass")
    xgrid = np.linspace(-10, 12, 221)
    b.plot(xgrid, [logistic(x) for x in xgrid], color="#222222", lw=.9)
    for i, n in enumerate((6, 12, 24, 48, 96)):
        batch = [(x, mass) for size, _, _, x, mass in data["two_phase"] if size == n]
        b.scatter(*zip(*batch), color=COLORS[i], s=8, label=f"{n}", alpha=.65, linewidth=0)
    b.legend(title="$n$", ncol=3, loc="lower right")
    panel(c, "c", "Typical-world suppression", "Episodes $N/n^2$", "Typical-world mass proxy")
    for i, row in enumerate(data["melting"]):
        c.plot(row["N_over_n2"], row["typical_proxy"], color=COLORS[i], label=row["n"])
    c.legend(title="$n$", ncol=2)
    panel(d, "d", "Exact Poisson window", "$t$ in $N=2n^3(\\log n+t)$", "$P(\\mathrm{DAG})$")
    rows = data["exact_critical_window"]["rows"]
    grid = [row["t"] for row in rows]
    d.plot(grid, [row["poisson"][0] for row in rows], color="#222222", label="Limit", lw=1.15)
    for i, n in enumerate((5, 6)):
        d.plot(grid, [r["full"][n]["modules"][0] for r in rows], color=COLORS[i],
               ls="--", label=f"Full {n}")
    for i, n in enumerate((12, 48, 120)):
        d.plot(grid, [r["modular"][n]["dag"] for r in rows], color=COLORS[i+2],
               ls=":", lw=1, label=f"Mod. {n}")
    d.legend(loc="upper left", fontsize=6, ncol=2, columnspacing=.7, handlelength=1.6)
    inset = d.inset_axes([.68, .12, .29, .28])
    for i, n in enumerate((5, 6)):
        inset.plot(grid, [r["full"][n]["nonmodular"] for r in rows], color=COLORS[i], lw=.8)
    inset.set(xticks=[-2, 3], yticks=[0, .5, 1], ylim=(0, 1))
    inset.set_title("Non-modular mass", fontsize=6, pad=2)
    inset.tick_params(labelsize=6, length=2, pad=1)
    save(fig, "fig2_statmech_eos_scaling.pdf")


def plot_universality(data):
    fig, ((a, b), (c, d)) = figure()
    panel(a, "a", "Alphabet and frustration", "Memory weight $\\lambda$", "One-trimer posterior")
    for i, row in enumerate(data["shift_posteriors"]):
        a.plot(row["lambda"], row["posterior"], label=f"$q={row['q']}$", c=COLORS[i])
        a.axvline(float(Fraction(row["critical"])), lw=.6, c=COLORS[i], alpha=.35)
    a.legend()
    panel(b, "b", "Random Boolean rules", "Fixed-point existence", "$E[\\log_2|\\mathrm{Fix}|\\mid |\\mathrm{Fix}|>0]$")
    for i, architecture in enumerate(("DAG", "Block DAG", "Random cyclic")):
        matches = [r for r in data["kauffman"] if r["architecture"] == architecture]
        for j, r in enumerate(matches):
            b.errorbar(r["consistency"], r["conditional_memory"], xerr=r["consistency_se"],
                       yerr=r["conditional_memory_se"], fmt=("o", "s", "D")[j],
                       ms=4, c=COLORS[i], lw=.8, label=architecture if not j else None)
    b.legend(loc="upper right")
    panel(c, "c", "Exact sparse Gibbs ensemble", "Edge penalty $\\beta\\gamma$", "Latch posterior mass")
    for i, row in enumerate(data["sparse"]["curves"]):
        c.plot(row["cost"], row["latch_mass"], color=COLORS[i],
               label=f"$n={row['n']}$, $p={row['p']}$")
    c.legend(loc="lower right", fontsize=6.8)
    escape = data["sparse"]["escape"]
    inset = c.inset_axes([.40, .24, .23, .29])
    inset.semilogy([x[0] for x in escape], [float(Fraction(x[1])) for x in escape],
                  color=COLORS[4], marker=".", lw=.8)
    inset.set(xticks=[2, 5, 8], yticks=[1e-3, 1e-6])
    inset.set_title("Ring failure", fontsize=6, pad=1)
    inset.tick_params(axis="both", labelsize=5, length=2)
    panel(d, "d", "SCC-size envelopes", "Copy-memory density $k/n$", "SCC quotient size $D/n$")
    for g in (2, 3):
        d.plot([0, 1/g], [1, 1/g], c="#444444", lw=.8, ls="--" if g == 2 else ":",
               label=f"$g={g}$")
    for i, row in enumerate(data["frontier"]):
        d.scatter(row["scaled_modules"], row["scaled_depth"], label=row["family"],
                  s=27, facecolors="none", edgecolors=COLORS[i], marker=("o", "s", "D", "^")[i])
    d.legend(loc="upper right", ncol=2, fontsize=6.2)
    save(fig, "fig3_cross_model_universality.pdf")


def plot_hierarchy(data):
    fig, (a, b) = figure(1, 2)
    panel(a, "a", "Sparse local-to-global filtration", "Scale threshold", "SCC block size")
    scales = data["hierarchy"]["sizes"][-1]["scales"]
    xx = [0] + [s["scale"]+1 for s in scales]
    sizes = [1] + [s["scc_size"] for s in scales]
    a.step(xx, sizes, where="post", color=COLORS[1], label="Sparse local-first")
    a.scatter(xx, sizes, s=18, color=COLORS[1])
    a.plot(xx, [1]+[3]*5, color=COLORS[4], ls="--", label="Dense, tournament quotients")
    a.plot(xx[1:], [3]*5, color=COLORS[0], ls=":", lw=2, label="Flat condensation")
    a.set(yscale="log", yticks=sizes, yticklabels=sizes, xticks=xx)
    a.legend(loc="upper left", fontsize=6.8)
    panel(b, "b", "Multiscale Gibbs selection", "Edge penalty $\\beta\\gamma$", "Crystallized mass")
    h = data["hierarchy"]
    for i, mass in enumerate(h["scale_mass"]):
        b.plot(h["cost"], mass, color=COLORS[i], label=f"Scale {i+1}")
    b.plot(h["cost"], h["joint_mass"], c="#222222", ls="--", label="Joint")
    b.legend(loc="lower right", fontsize=7)
    tree = b.inset_axes([.37, .16, .35, .27])
    for ell in range(3):
        width = 3**ell
        for start in range(0, 27, 3*width):
            x = [start+(2*j+1)*width/2 for j in range(3)]
            tree.plot([x[0], x[-1]], [ell+1]*2, color=COLORS[ell], lw=.7)
            for p in x:
                tree.plot([p, p], [ell, ell+1], color=COLORS[ell], lw=.65)
    tree.set(xticks=[], yticks=[])
    for spine in tree.spines.values():
        spine.set_visible(False)
    save(fig, "fig4_multiscale_dendrogram.pdf")


def plot_observer_universality(data):
    fig, ((a, b), (c, d)) = figure()
    transition = data["observer_measure_transition"]["models"]
    universality = data["permutation_group_universality"]
    labels = {"Z2": r"$\mathbb{Z}_2$", "Z4": r"$\mathbb{Z}_4$", "S4": r"$S_4$"}
    for color, (label, rows) in zip(COLORS, transition.items()):
        alpha = [r["alpha"] for r in rows]
        a.plot(alpha, [r["full_dag"] for r in rows], color=color, label=labels[label])
        a.plot(alpha, [r["two_class_dag"] for r in rows], color=color, ls="--", lw=1)
        divergence = data["critical_divergence_alpha_to_one"][label]["rows"]
        delta = [r["delta"] for r in divergence]
        b.loglog(delta, [r["exact"] for r in divergence], color=color)
        b.loglog(delta, [r["asymptotic"] for r in divergence], color=color, ls="--", lw=1)
    a.axvline(1, color=".35", ls=":", lw=.8)
    a.set(ylim=(-.03, 1.03), xticks=[0, .5, 1, 1.5, 2])
    a.legend(loc="upper right", ncols=3)
    a.text(1.05, .53, "Neutral at $\\alpha=1$\n"
           "Giant-SCC switch at $B=13/2$\n"
           "(outside plotted range)", fontsize=7)
    panel(a, "a", "Observer-measure transition", r"Observer exponent $\alpha$", "DAG posterior")
    panel(b, "b", "Critical divergence", r"$1-\alpha$", r"$N_c/(n^3\log n)$")
    b.text(.047, 900, r"Dashed asymptotes" "\n" r"Slope $-1$", fontsize=7)
    alphabet = universality["alphabet"]
    q = [r["q"] for r in alphabet]
    for color, key, label in zip(COLORS, ("cyclic_kappa", "symmetric_kappa"),
                                 (r"$\mathbb{Z}_q$", r"$S_q$")):
        c.plot(q, [float(Fraction(r[key])) for r in alphabet], "o-", ms=2.5,
               color=color, label=label)
    c.axhline(exp(-1), color=".55", ls=":", lw=.8)
    c.set(xticks=[2, 5, 10, 15, 20], ylim=(.29, 1.01))
    c.legend(loc="center right")
    panel(c, "c", "Derangements set the threshold", "Alphabet size", r"$\kappa_\Gamma = n^3 \lambda_c$")
    for color, (label, alphas) in zip(COLORS, universality["unified_windows"].items()):
        for (alpha, rows), style in zip(alphas.items(), ("-", "--", ":")):
            d.plot([r["t"] for r in rows], [r["full_dag"] for r in rows], color=color,
                   alpha=.8, lw=1.2, ls=style, label=labels[label] if alpha == "0" else None)
    t = np.linspace(-1.75, 3, 150)
    d.plot(t, np.exp(-np.exp(-t)/3), "k--", lw=1, label="Poisson limit")
    d.legend(loc="lower right")
    panel(d, "d", "Rescaled critical window", r"$t=(1-B_\alpha) N/n^3-\log n$", "DAG posterior")
    save(fig, "fig5_observer_measure_universality.pdf")


def main():
    rng = [np.random.default_rng(s) for s in np.random.SeedSequence(SEED).spawn(2)]
    tournament = modular_census()
    hardness = [int(depth) for g, depth, fvs, _, _, _, _ in tournament["census_rows"]
                if g == 3 and fvs == 1 and depth == 1]
    assert hardness
    grid = np.linspace(.0016, .0046, 121)
    shift_posteriors = []
    for q in range(2, 6):
        critical = Fraction(q-1, q*6**3)
        shift_posteriors.append({
            "q": q, "critical": str(critical), "lambda": grid.tolist(), "episodes": 12000,
            "posterior": [logistic(log(4/3)+12000*(log1p(-float(critical))-log1p(-lam)))
                          for lam in grid],
        })
    frontier = []
    for family, n, g, indices in (("Tournament", 6, 3, [0, 1, 2]),
                                   ("Shift rings", 15, 3, [1, 2, 4]),
                                   ("Boolean blocks", 10, 2, [1, 3, 5]),
                                   ("Sparse latches", 8, 2, [1, 2, 3])):
        depths = []
        for m in indices:
            edges = [(v, v//g*g + (v+1)%g) for v in range(g*m)]
            if family == "Tournament":
                block_id = [v//g if v < g*m else m+v-g*m for v in range(n)]
                edges += [(u,v) for u,v in combinations(range(n), 2) if block_id[u] < block_id[v]]
            if family == "Boolean blocks":
                edges += [(v-2, v) for v in range(2, n)]
            depth = len(strongly_connected_components(n, edges))
            assert depth == n-(g-1)*m
            depths.append(depth/n)
        frontier.append({"family": family, "scaled_modules": [m/n for m in indices],
                         "scaled_depth": depths})
    result = {"seed": SEED, "tournament": tournament, "hard_trimer": hard_trimers(),
              "two_phase": two_phase(), "melting": melting(rng[0]), "shift_census": shift_rings(),
              "exact_critical_window": exact_critical_window(tournament),
              "shift_posteriors": shift_posteriors, "kauffman": kauffman(rng[1]), "sparse": sparse(),
              "hierarchy": hierarchy(), "frontier": frontier, "rigidity_depths": [min(hardness), *(s["depths"][0] for s in tournament["summaries"][1:3])]}
    result["observer_measure_transition"], result["permutation_group_universality"] = (
        observer_and_group_experiments())
    result["critical_divergence_alpha_to_one"] = critical_divergence(
        result["permutation_group_universality"]["thresholds"])
    result["supercritical_alpha_gt_one_census"] = supercritical_census()
    (ROOT / "experiments/crystallization_results.json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n")
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8, "pdf.fonttype": 42,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.linewidth": .7, "legend.frameon": False, "legend.fontsize": 7})
    plot_mechanism(result)
    plot_statmech(result)
    plot_universality(result)
    plot_hierarchy(result)
    plot_observer_universality(result)


if __name__ == "__main__":
    main()
