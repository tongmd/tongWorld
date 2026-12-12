"""Exact checks for categorical profiles and continuous readings (Python 3)."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json


def optimal_mismatches(columns, n_rows):
    """Try all two-profile codebooks. Labels can be chosen column by column."""
    return min(
        sum(min((x ^ a).bit_count(), (x ^ b).bit_count()) for x in columns)
        for a, b in combinations_with_replacement(range(1 << n_rows), 2)
    )


def all_subgrid_check():
    # Delete one observed column and take the average over all deletions.
    # Its normalized optimal loss is bounded above by the full optimum.
    distribution = Counter()
    small = {a: optimal_mismatches(a, 3) for a in product(range(8), repeat=3)}
    for columns in product(range(8), repeat=4):
        full = optimal_mismatches(columns, 3)
        deleted = sum(small[columns[:j] + columns[j + 1:]] for j in range(4))
        assert deleted <= 3 * full
        distribution[full] += 1
    return dict(sorted(distribution.items()))


def surviving_wirings(columns, n_rows):
    return sum(
        all((a, b)[k] == x for x, k in zip(columns, labels))
        for a, b in product(range(1 << n_rows), repeat=2)
        for labels in product(range(2), repeat=len(columns))
    )


def categorical_counts(q):
    """Exhaust all four-column records, grouping by minimum required capacity."""
    profiles = q ** 3
    histogram = Counter(len(set(record)) for record in product(range(profiles), repeat=4))
    # Partition the four contexts, then assign distinct profiles to the parts.
    assignments = 1
    for k, partitions in enumerate((1, 7, 6, 1), start=1):
        assignments *= profiles - k + 1
        assert histogram[k] == assignments * partitions
    assert sum(histogram.values()) == q ** 12
    return {k: sum(histogram[j] for j in range(1, k + 1)) for k in range(1, 5)}


def continuous_check():
    """Integrate the joint min/max density 12 (max-min)^2 by range."""
    checks = {}
    for step in range(1, 51):
        width = Fraction(step, 50)
        # Simpson is exact for this cubic range density.
        def density(t):
            return 12 * t**2 * (1 - t)
        p = width * (4 * density(width / 2) + density(width)) / 6
        assert p == 4 * width**3 - 3 * width**4
        if step in (5, 15, 25, 50):
            checks[str(width / 2)] = str(p)
    return checks


def main():
    histogram = all_subgrid_check()
    # There are 8 constant arrays and 28 unordered pairs of profiles,
    # each yielding 2^4-2 surjections on the four context labels.
    assert histogram[0] == 8 + 28 * (2**4 - 2)
    frozen = surviving_wirings((0, 0, 0, 0), 2)
    two_types = surviving_wirings((0, 1, 1, 1), 2)
    three_types = surviving_wirings((0, 1, 2, 2), 2)
    assert frozen >= 2**4 and two_types == 2 and three_types == 0
    # All 3x4 iid fair arrays have weight 2^-12. Acceptance on one
    # such block cannot change the distribution on a disjoint iid block.
    pass_rate = Fraction(histogram[0], sum(histogram.values()))
    print(json.dumps({
        "categorical_pass_counts_by_capacity": {q: categorical_counts(q) for q in (2, 3)},
        "four_uniform_readings_pass_probability_by_tolerance": continuous_check(),
        "shape": [3, 4], "context_states": 2,
        "tables": sum(histogram.values()),
        "histogram_of_optimal_mismatch_count": histogram,
        "zero_tolerance_fair_noise_pass_probability": str(pass_rate),
        "mean_subgrid_check": "all tables passed",
        "exact_wiring_counts_2_by_4": [frozen, two_types, three_types],
    }, indent=2))


if __name__ == "__main__":
    main()
