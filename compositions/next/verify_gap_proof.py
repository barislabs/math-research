"""Exact certificate and independent checks for GapProof.md."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path


SPREAD = 4


def convolve(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


@cache
def r_power(k):
    result = [1]
    for _ in range(k):
        result = convolve(result, [1, 1, -1])
    return result


def coefficients(offsets):
    """Use the expansion of the numerator over subsets of factors."""
    k = len(offsets)
    subsets = Counter({(0, 0): 1})
    for offset in offsets:
        additions = {(size+1, total+offset): count for (size, total), count in subsets.items()}
        subsets.update(additions)

    @cache
    def coefficient(g, rank):
        total = 0
        for (size, offset), multiplicity in subsets.items():
            remaining = rank - size*(g+1) - offset
            if remaining >= 0:
                value = sum(c * comb(remaining - power + k-1, k-1)
                            for power, c in enumerate(r_power(k-size)) if power <= remaining)
                total += (-1)**size * multiplicity * value
        return total

    return coefficient


def forward_differences(values):
    while values:
        yield values[0]
        values = [right-left for left, right in zip(values, values[1:])]


def newton_basis(function, degree):
    rows = [list(forward_differences([function(i, j) for j in range(degree+1)]))
            for i in range(degree+1)]
    return [list(forward_differences(list(column))) for column in zip(*rows)]


def strata(k, spread):
    limit = max(2*k, k*spread) + 1
    for quotient in range(k+1):
        for offset in range(limit+1):
            def at(u, v, quotient=quotient, offset=offset):
                return limit+1+u, quotient*(limit+2+u)+offset

            yield (quotient, offset), at

        def middle(u, v, quotient=quotient):
            offset = limit+1+u
            g = offset+v+1
            return g, quotient*(g+1)+offset

        yield (quotient, 'middle'), middle

        def last(u, v, quotient=quotient):
            g = limit+1+u
            return g, quotient*(g+1)+g

        yield (quotient, 'last'), last


def factor(g, maximum=2):
    result = convolve([1]*(maximum-1), [1]*(g+1))
    if len(result) == maximum-1:
        result.append(0)
    result[maximum-1] += 1
    return result


def direct_product(gaps, maximum=2):
    result = [1]
    for g in gaps:
        result = convolve(result, factor(g, maximum))
    return result


def unimodal(values):
    falling = False
    for a, b in zip(values, values[1:]):
        if a > b:
            falling = True
        elif a < b and falling:
            return False
    return True


def verify_short_products():
    triple_bases = finite_bases = patterns = regions = 0
    for tail in combinations_with_replacement(range(SPREAD+1), 2):
        for g in range(3, max(3*SPREAD+10, 5*SPREAD+1)):
            assert unimodal(direct_product((g, *(g+e for e in tail)))), (g, tail)
            triple_bases += 1

    for k in range(4, 8):
        for tail in combinations_with_replacement(range(SPREAD+1), k-1):
            offsets = (0, *tail)
            coefficient = coefficients(offsets)
            limit = max(2*k, k*max(offsets)) + 1
            for g in range(3, limit+1):
                p = direct_product([g+e for e in offsets])
                assert p == [coefficient(g, n) for n in range(len(p))], (offsets, g)
                assert all(a*a >= l*r for l, a, r in zip(p, p[1:], p[2:])), (offsets, g)
                finite_bases += 1

            def determinant(g, n):
                return coefficient(g, n)**2 - coefficient(g, n-1)*coefficient(g, n+1)

            degree = 2*k-2
            for name, argument in strata(k, max(offsets)):
                data = newton_basis(lambda u, v: determinant(*argument(u, v)), degree)
                assert all(value >= 0 for row in data for value in row), (offsets, name)
                assert all(data[j][i] == 0 for i in range(degree+1) for j in range(degree+1)
                           if i+j > degree), (offsets, name)
                regions += 1
            coefficient.cache_clear()
            patterns += 1
    return triple_bases, finite_bases, patterns, regions


def host(gaps, maximum):
    return (1,)*gaps[0]+tuple(part for g in gaps[1:] for part in (maximum,)+(1,)*g)


def verify_rank_identities():
    shared = Path(__file__).resolve().parents[1] / 'search_compositions.py'
    greedy = run_path(str(shared))['greedy_ranks']
    random = Random(313122)

    def verify(gaps, maximum, new_gap):
        initial = host(gaps, maximum)
        extension = host([*gaps, new_gap], maximum)
        q, new_q = greedy(initial)[::-1], greedy(extension)[::-1]
        p = direct_product(gaps, maximum)
        diff = [0] * (len(new_q)+1)
        for i, count in enumerate(p):
            diff[i] += count
        for i, count in enumerate(convolve([1]*(maximum-1), q), new_gap+1):
            diff[i] -= count
        diff[-1] -= 1
        assert diff == [a-b for a, b in zip(new_q+[0], [0]+new_q)], (gaps, maximum, new_gap)
        assert unimodal(new_q), (gaps, maximum, new_gap)

    for _ in range(120):
        maximum = random.randrange(2, 8)
        gaps = [random.randrange(0, 8) for _ in range(random.randrange(1, 7))]
        degree = len(direct_product(gaps, maximum))-1
        verify(gaps, maximum, degree-1+random.randrange(0, 7))

    for trial in range(120):
        gaps = [random.randrange(0, 3) for _ in range(random.randrange(0, 5))]
        for _ in range(random.randrange(0, 4)):
            g = random.randrange(3, 25)
            gaps.extend(g+random.randrange(0, SPREAD+1) for _ in range(random.randrange(4, 8)))
        gaps.extend(random.randrange(3, 25) for _ in range(random.randrange(1, 4)))
        random.shuffle(gaps)
        if len(gaps) == 1:
            gaps.insert(0, 0)
        verify(gaps[:-1], 2, gaps[-1])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    triples, bases, patterns, regions = verify_short_products()
    print(f'{triples} direct triple checks and {bases} direct log-concavity bases')
    print(f'{patterns} offset patterns, {regions} unbounded nonnegative Newton certificates')
    verify_rank_identities()
    print('240 independent greedy checks of the rank-difference identity and both families')
