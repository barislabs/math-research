"""Rebuild the gap tests without importing the owner's verifier."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb


def binary_product(lengths):
    p = [1]
    for g in lengths:
        n = len(p)
        p.extend([0] * max(1, g))
        window, result = 0, []
        for i, x in enumerate(p):
            window += x
            if i >= g+1:
                window -= p[i-g-1]
            result.append(window + (p[i-1] if i else 0))
        p = result
        assert len(p) == n + max(g, 1)
    return p


def one_peak(values):
    i = values.index(max(values))
    return values[:i+1] == sorted(values[:i+1]) and values[i:] == sorted(values[i:], reverse=True)


def determinants(offsets, g):
    p = binary_product([g+e for e in offsets])
    assert len(p) == g * len(offsets) + sum(offsets) + 1
    assert all(x > 0 for x in p)
    d = [x*x-l*r for x,l,r in zip(p, [0]+p, p[1:]+[0])]
    assert min(d) >= 0
    return d + [0]*(3*g+3)


def weights(d):
    return [[(-1)**(n-i) * comb(n, i) for i in range(n+1)] for n in range(d+1)]


def transform(w, vector):
    return [sum(x*y for x,y in zip(row, vector)) for row in w]


def basis(w, u):
    return [comb(u, n) for n in range(len(w))]


def audit_patterns():
    stats = Counter()
    for k in range(3, 8):
        order = 2*k-1  # one more than the degree bound
        w = weights(order)
        z = range(order+1)
        u0, v0 = 27, 21
        far_u, far_v = basis(w, u0), basis(w, v0)
        for tail in combinations_with_replacement(range(5), k-1):
            offsets = (0, *tail)
            if k == 3:
                for g in [*range(3,105), 314]:
                    p = binary_product([g+e for e in offsets])
                    assert one_peak(p)
                    stats['triple' if g < 22 else 'triple extra'] += 1
                continue
            stats['patterns'] += 1
            L = 1 + k*max(2, offsets[-1])

            @lru_cache(maxsize=None)
            def det(g):
                return determinants(offsets, g)

            for g in range(3, L+1):
                det(g)
                stats['finite'] += 1
            for q in range(k+1):
                def value(g, c):
                    return det(g)[q*(g+1)+c]

                for c in [*range(L+1), None]:
                    def edge(u):
                        g = L+1+u
                        return value(g, c if c is not None else g)
                    a = transform(w, [edge(i) for i in z])
                    assert min(a) >= 0 and a[-1] == 0
                    assert sum(x*y for x,y in zip(a,far_u)) == edge(u0)
                    stats['strata'] += 1

                def interior(u,v):
                    return value(L+2+u+v, L+1+u)
                rows = [transform(w, [interior(i,j) for j in z]) for i in z]
                coefficients = [transform(w,col) for col in zip(*rows)]
                assert min(map(min, coefficients)) >= 0
                assert not any(coefficients[j][i] for j in z for i in z if i+j >= order)
                assert sum(far_u[i]*far_v[j]*coefficients[j][i]
                           for j in z for i in z) == interior(u0,v0)
                stats['strata'] += 1
            det.cache_clear()
    print(stats)


def direct(gaps, M):
    w = []
    for i, g in enumerate(gaps):
        if i:
            w.append(M)
        w.extend([1]*g)
    options = product(*(range(x+1) for x in w))
    words = {tuple(x for x in s if x) for s in options}
    counts = Counter(map(sum, words))
    return [counts[n] for n in range(sum(w), -1, -1)]


def check_identities():
    stats = Counter()
    for M in range(2, 8):
        for k in range(1, 1+12//M):
            for gaps in combinations_with_replacement(range(13-k*M), k+1):
                if sum(gaps)+k*M > 12:
                    continue
                after = direct(gaps, M)
                assert one_peak(after)
                for g in set(gaps):
                    old = list(gaps)
                    old.remove(g)
                    q = direct(old, M)
                    N = len(q)-1
                    P = [0]*(N+M+1)
                    for j, a in enumerate(q):
                        for t in range(M):
                            P[j+t] += a
                        P[j+M] -= a
                    P[-1] += 1
                    assert min(P) >= 0
                    degree = max(i for i, x in enumerate(P) if x)
                    assert degree == sum(M+h-min(2,h+1) for h in old)
                    if g+1 >= degree:
                        stats['dominant'] += 1
                    if M == 2:
                        assert P[:degree+1] == binary_product(old)
                    expected = P + [0]*(g+1)
                    for j, a in enumerate(q):
                        for t in range(M-1):
                            expected[j+g+1+t] -= a
                    expected[-1] -= 1
                    assert expected == [x-y for x,y in zip(after+[0],[0]+after)]
                    stats['rank identities'] += 1
    print(stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check_identities()
    audit_patterns()
