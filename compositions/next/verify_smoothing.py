"""Check the coefficient bound and exchangeability formula in Smoothing.md."""

from fractions import Fraction
from math import ceil, comb
from random import Random

from verify_gap_proof import convolve


def binomial_row(s):
    row = [1]
    for k in range(s):
        row.append(row[-1] * (s-k) // (k+1))
    return row


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def hypergeometric(values, marked, unmarked, draws):
    numerator = sum(value * choose(marked, j) * choose(unmarked, draws-j)
                    for j, value in enumerate(values))
    return numerator / comb(marked+unmarked, draws)


def verify_exchangeability():
    random = Random(523973)
    count = 0
    for g in range(2, 8):
        for s in range(6):
            v = [Fraction(random.randrange(1, 21), random.randrange(1, 11)) for _ in range(g+1)]
            D = s+g
            u = [hypergeometric(v, g, s, n) for n in range(D+1)]
            second = [c-2*b+a for a, b, c in zip(v, v[1:], v[2:])]
            for n in range(D-1):
                lhs = u[n+2]-2*u[n+1]+u[n]
                rhs = Fraction(g*(g-1), D*(D-1))*hypergeometric(second, g-2, s, n)
                assert lhs == rhs, (g, s, n)
                count += 1
    return count


def log_concave(values):
    return all(a*a >= l*r for l, a, r in zip(values, values[1:], values[2:]))


def verify_bound():
    random = Random(28131)
    for g in range(3, 10):
        s = g*(g-1)*(comb(g, g//2)-1)
        assert log_concave(convolve([1, 2]+[1]*(g-1), binomial_row(s))), g
    for _ in range(80):
        g = random.randrange(2, 7)
        coefficients = [random.randrange(1, 11) for _ in range(g+1)]
        values = [Fraction(a, comb(g, j)) for j, a in enumerate(coefficients)]
        D = max(g, 1+ceil(g*(g-1)*(max(values)/min(values)-1)))
        assert log_concave(convolve(coefficients, binomial_row(D-g))), coefficients


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    examples = verify_exchangeability()
    verify_bound()
    print(f'{examples} exact exchangeability checks and 87 smoothing-bound checks')
