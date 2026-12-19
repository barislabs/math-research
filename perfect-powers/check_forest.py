"""Finite checks for the forest argument in Sharp.md."""
from collections import Counter
from itertools import product
from math import floor, log, prod


def connected(root, edges):
    seen = {root}
    for _ in edges:
        for a, b in edges:
            if a in seen or b in seen:
                seen.update((a, b))
    return seen


def check(m, primes):
    colours = range(m)
    slots = range(len(primes))
    sources = tuple(i % m for i in slots)
    small = [prod(p for j, p in enumerate(primes) if sources[j] == c) for c in colours]
    bins = [floor(log(log(p))) for p in primes]
    assert min(bins) >= 0
    order = sorted(slots, key=bins.__getitem__, reverse=True)
    counts = Counter()
    for dest in product(colours, repeat=len(primes)):
        edge = list(zip(sources, dest))
        forest = {}
        for j in order:
            if dest[j] not in connected(sources[j], list(forest.values())):
                forest[j] = edge[j]
        assert len(forest) < m
        # A non-pivot slot can only move inside a component already joined
        # at its own or a higher level. Tied bins and parallel edges matter.
        score = 0
        for h in range(max(bins) + 1):
            active = [e for j, e in forest.items() if bins[j] >= h]
            component = [connected(i, active) for i in colours]
            assert all(dest[j] in component[sources[j]] for j in slots if bins[j] == h)
            score += m - len(set(map(frozenset, component)))
        assert score == sum(1 + bins[j] for j in forest)
        # A cut on the source side determines one pivot from the other slots.
        # Exact integer inequalities test the factor-two log tolerance.
        new = [prod(p for j, p in enumerate(primes) if dest[j] == c) for c in colours]
        balanced = all(a <= 2*b and b <= 2*a for a, b in zip(small, new))
        if balanced:
            counts['balanced'] += 1
        for j, (a, b) in forest.items():
            side = connected(a, [e for u, e in forest.items() if u != j])
            assert b not in side
            assert all((u in side) == (v in side) for i, (u, v) in forest.items() if i != j)
            num = prod(primes[i] for i in slots if i not in forest and dest[i] in side)
            den = prod(primes[i] for i in slots if i not in forest and sources[i] in side)
            assert prod(new[i] for i in side)*den*primes[j] == prod(small[i] for i in side)*num
            if balanced:
                assert num <= (2**len(side))*den*primes[j]
                assert den*primes[j] <= (2**len(side))*num
            counts['cuts'] += 1
        counts['assignments'] += 1
    assert counts['balanced'] > 1
    print(m, 'colours', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check(2, (3, 5, 17, 19, 2017, 2027, 2053, 2063))
    check(3, (3, 5, 7, 17, 19, 23, 2017, 2027, 2053))
    check(4, (7, 11, 13, 17, 2017, 2027, 2053, 2063))
