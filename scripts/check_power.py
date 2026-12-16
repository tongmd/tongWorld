"""Independent finite checks for PowerDigits, PowerLevel and PowerSteps.

For small periods, count all monic pairs whose product vanishes in
(Z/p^b)[X]/(X^n - 1), including degrees with L+R > n. No hypothesis
is imposed on the quotient. For larger periods enumerate every subset
of the required cyclotomic degrees and every allowed tail degree.
"""
from itertools import product
from collections import defaultdict


def cap(p, a, b, r):
    """Translation of PowerDigits.ramCap for positive precision."""
    if not a or b == 1:
        return min(p**a, r)
    d = p**a - p**(a-1)
    take = d if d <= r else 0
    return take + cap(p, a-1, b-1, r-take)


def order(v, p):
    """Order at 1 in F_p[X], using synthetic division on low-to-high coefficients."""
    w = [x % p for x in v]
    for i in range(len(v)):
        for k in range(len(w)-2, -1, -1):
            w[k] = (w[k] + w[k+1]) % p
        if w[0]:
            return i
        w.pop(0)
    return len(v)


def cyclic(A, B, n):
    c = [0]*n
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            c[(i+j) % n] += x*y
    return c


def monics(p, n):
    # Mod p, X^n-1 = (X-1)^n, so both orders must add to at least n.
    groups = []
    for degree in range(n):
        by_order = defaultdict(list)
        for v in product(range(p), repeat=degree):
            A = v + (1,)
            by_order[order(A, p)].append(A)
        groups.append(by_order)
    return groups


def lift_count(n, p, left, right, L, R):
    """Exhaust all seeds over F_p, counting every lift to precision two.

    At a seed (A,B) of orders i,j, new digits U,V of degrees < L,< R
    must satisfy BU+AV = -AB/p in the cyclic algebra over F_p. Since
    i+j >= n, we have L >= n-j and R >= n-i. The allowed shifts of B
    therefore span its whole ideal, and likewise for A. The sum is the
    ideal of (X-1)^min(i,j), of dimension n-min(i,j).
    """
    first = second = 0
    for i, row in left.items():
        for j, col in right.items():
            if i+j < n:
                continue
            first += len(row)*len(col)
            for A, B in product(row, col):
                c = cyclic(A, B, n)
                assert all(x % p == 0 for x in c)
                if order([x//p for x in c], p) >= min(i, j):
                    second += p**(L+R-n+min(i, j))
    return first, second


def brute_count(n, p, b, left, right, L, R):
    """Check each pair of lifts literally, using only the mod-p filter."""
    m = p**b
    found = tested = 0
    for i, row in left.items():
        for j, col in right.items():
            if i+j < n:
                continue
            for A, B in product(row, col):
                for tail in product(range(m//p), repeat=L+R):
                    C = tuple(x+p*t for x, t in zip(A, tail[:L])) + (1,)
                    D = tuple(x+p*t for x, t in zip(B, tail[L:])) + (1,)
                    tested += 1
                    if all(x % m == 0 for x in cyclic(C, D, n)):
                        found += 1
    return found, tested


def small():
    cells = padded = fails = literal = seeds = lifts = 0
    for p, a, max_b in [(2, 0, 3), (2, 1, 4), (2, 2, 3), (2, 3, 2),
                        (3, 1, 3), (3, 2, 2), (5, 1, 2)]:
        n = p**a
        groups = monics(p, n)
        for L in range(n):
            for R in range(L, n):
                args = n, p, groups[L], groups[R], L, R
                base, second = lift_count(*args)
                seeds += base
                lifts += second
                for b in range(1, max_b+1):
                    if b == 1:
                        count = base
                    elif n <= 4 or (p, L, R) in {(5, 3, 3), (3, 5, 5)}:
                        count, tested = brute_count(n, p, b, *args[2:])
                        literal += tested
                        assert tested == base*p**((b-1)*(L+R))
                        if b == 2:
                            assert count == second
                    else:
                        assert b == 2
                        count = second
                    for l, r in [(L, R)] + ([(R, L)] if L < R else []):
                        assert bool(count) == (l + cap(p, a, b, r) >= n), (p,a,b,l,r,count)
                        cells += 1
                        if l+r > n:
                            padded += 1
                            fails += not count
        # Outside 0..n-1 a monic multiple of X^n-1 supplies a direct witness.
        for L, R in product(range(n+2), repeat=2):
            if max(L, R) < n:
                continue
            A, B = [0]*L + [1], [0]*R + [1]
            if L >= n:
                A[L-n] = -1
            else:
                B[R-n] = -1
            assert not any(cyclic(A, B, n))
            for b in range(1, max_b+1):
                assert L + cap(p,a,b,R) >= n
                cells += 1
                padded += L+R > n
    assert 0 < fails < padded
    print("ordered degree tests", cells, "padded", padded, "padded failures", fails)
    print("L<=R seeds", seeds, "precision-two solutions", lifts, "literal lift tests", literal)


def quotient_test(B, n, m):
    """With B monic (leading coefficient implicit), test B | (X^n-1)*G
    over Z/m for a monic G of degree 0 or 1. Return both answers.

    A positive test recovers A as the monic quotient of degree n+deg G-deg B.
    """
    r = len(B)
    v = [0]*(r-1) + [1]
    for _ in range(n-r+1):
        v = [(x-v[-1]*y) % m for x, y in zip([0]+v[:-1], B)]
    v[0] = (v[0]-1) % m
    if not any(v):
        return True, True
    # Test (X+c)*v == 0 mod B at every possible c.
    w = [(x-v[-1]*y) % m for x, y in zip([0]+v[:-1], B)]
    i = next(i for i, x in enumerate(v) if x)
    for c in range(m):
        if (w[i]+v[i]*c) % m == 0 and all((x*c+y) % m == 0 for x,y in zip(v,w)):
            return False, True
    return False, False


def quotients():
    checks = trials = fails = 0
    for p, a, r in [(3, 3, 5), (5, 2, 2), (5, 2, 3)]:
        n = p**a
        m = 1
        candidates = [(0,)*r]
        # Any solution reduces to one at each lower precision. Only a
        # degree-one test is needed for pruning, since G=1 implies G=X.
        for b in range(1, 4):
            m *= p
            exact = False
            good = []
            for old in candidates:
                for digits in product(range(p), repeat=r):
                    B = tuple(x+(m//p)*y for x,y in zip(old,digits))
                    e, q = quotient_test(B, n, m)
                    trials += 1
                    if q:
                        good.append(B)
                    exact |= e
            candidates = good
            for s, found in enumerate((exact, bool(good))):
                assert found == (cap(p, a, b, r) >= r-s), (p,a,b,r,s)
                checks += 1
            fails += not good
    assert fails
    print("degree-zero/one quotient tests", checks, "right factors tried", trials, "padded failures", fails)


def large():
    tests = jumps = grids = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        a = 0
        while p**a <= 50000:
            n = p**a
            previous = None
            for b in range(1, a+4):
                k = max(0, a-b+1)
                tail = p**k
                degrees = set(range(tail+1))
                for j in range(k, a):
                    degrees |= {d + (p-1)*p**j for d in degrees}
                expected = n+1 if p == 2 else (tail+1)*2**(a-k)
                assert len(degrees) == expected
                last = 0
                row = []
                for r in range(n+2):
                    if r in degrees:
                        last = r
                    assert cap(p, a, b, r) == last, (p,a,b,r,last)
                    row.append(max(r, n-last))
                if previous is not None:
                    assert all(x <= y for x, y in zip(previous, row))
                    change = p >= 5 and b <= a+1 or p == 3 and b <= a
                    assert (previous != row) == change, (p,a,b)
                    if change:
                        jumps += 1
                        if p >= 5:
                            r = 2*tail
                            assert row[r] - previous[r] == tail
                        else:
                            r = tail+1
                            assert row[r] - previous[r] == 1
                previous = row
                grids += 1
                tests += len(row)
            a += 1
    print("degree grids", grids, "rank tests", tests, "strict precision steps", jumps)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    small()
    quotients()
    large()
