"""Independent exact finite checks; no Lean builds or manuscript edits.

For a fixed state, replacing exactly its violated equations yields a solution.
Conversely every clamp solution must clamp each equation violated by that state.
Thus minimum repair equals min_state(number of violated original equations).
This enumerates that alternative characterization, not the Lean implementation.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

OUT = Path(__file__).resolve().parent

def check(n):
    pairs = [(u, v) for v in range(n) for u in range(v)]
    worlds = []
    states = list(product((0, 1), repeat=n))
    for bits in product((0, 1), repeat=len(pairs)):
        edge = [[False] * n for _ in range(n)]
        for (u, v), b in zip(pairs, bits):
            edge[u][v], edge[v][u] = bool(b), not bool(b)
        triangles = [(a, b, c) for a in range(n) for b in range(a + 1, n)
                     for c in range(b + 1, n)
                     if ((edge[a][b] and edge[b][c] and edge[c][a]) or
                         (edge[b][a] and edge[c][b] and edge[a][c]))]
        hist = Counter()
        zero_bias_count = 0
        self_parent_count = 0
        for slots in product(range(n), repeat=n):
            active = [slots[v] if edge[slots[v]][v] else None for v in range(n)]
            for signs in states:
                repair = min(sum(x[v] != (signs[v] if active[v] is None
                                          else x[active[v]] ^ signs[v])
                                 for v in range(n)) for x in states)
                hist[repair] += 1
                if not any(signs):
                    assert repair == 0
                    zero_bias_count += 1
                if tuple(range(n)) == slots:
                    assert repair == 0
                    self_parent_count += 1
        total = (2 * n) ** n
        assert sum(hist.values()) == total
        assert self_parent_count == 2 ** n
        assert Fraction(hist[0], total) >= Fraction(1, n ** n)
        assert zero_bias_count == n ** n
        assert (hist[0] == total) == (not triangles)
        if triangles:
            assert 1 - Fraction(hist[0], total) >= Fraction(1, 8 * n ** 3)
        ranks = [sum(edge[u][v] for u in range(n)) for v in range(n)]
        if not triangles:
            assert sorted(ranks) == list(range(n))
            assert all(edge[u][v] == (ranks[u] < ranks[v])
                       for u in range(n) for v in range(n))
        worlds.append({"triangles": len(triangles), "repair_histogram": dict(hist)})
    classes = Counter((w["triangles"], tuple(sorted(w["repair_histogram"].items())))
                      for w in worlds)
    return {"n": n, "world_count": len(worlds),
            "ordered_world_count": sum(w["triangles"] == 0 for w in worlds),
            "tasks_per_world": (2 * n) ** n,
            "classes": [{"triangles": tri, "repair_histogram": dict(hist), "worlds": num}
                        for (tri, hist), num in sorted(classes.items())]}

results = [check(n) for n in (1, 2, 3, 4)]
# One cyclic 3-world: all 4 odd sign patterns on its only active cycle fail.
assert results[2]["classes"] == [
    {"triangles": 0, "repair_histogram": {0: 216}, "worlds": 6},
    {"triangles": 1, "repair_histogram": {0: 212, 1: 4}, "worlds": 2},
]
g, q0, a = Fraction(3, 4), Fraction(1, 2), Fraction(53, 54)
shared_limit = g / (g + (1 - g) * (1 - q0))
assert shared_limit == Fraction(6, 7)
checks = {
    "kind": "exact exhaustive finite arithmetic, independent source sanity check",
    "results": results,
    "algebraic_controls": {
        "n3_zero_budget_cyclic_success": str(a),
        "n3_fresh_half_zero_half_full_success": str((1 - q0) + q0 * a),
        "n3_uniform_prior_shared_budget_ordered_limit": str(shared_limit),
        "n3_fresh_budget_ordered_limit": "1",
        "one_unit_budget_n3_n4": "all worlds pass; all repair histogram support lies in {0,1}",
        "correlated_full_support_marginals": "uniform parent slots, uniform global even-parity sign vector on 3 vertices: all individual (slot, sign) marginals uniform, triangle always even, all worlds pass",
        "zero_price_triangle_vertex": "zero budget can clamp a free vertex, removing the only possible 3-cycle obstruction",
        "varying_prior": "for one ordered and one cyclic world with success p<1, choose good prior mass p^(2N)/(1+p^(2N)); selected good posterior p^N/(1+p^N) tends to 0",
    },
}
(OUT / "exact_source_checks.json").write_text(json.dumps(checks, indent=2) + "\n")
print(json.dumps(checks, indent=2))
