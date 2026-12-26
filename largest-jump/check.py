"""Exact finite and limiting checks for the largest adjacent jump in a 132-avoider."""

import argparse
from collections import Counter
import csv
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb
import sys


@cache
def catalan(n):
    return comb(2 * n, n) // (n + 1)


@cache
def first_at_least(n, bound):
    if bound > n:
        return 0
    return catalan(n) - sum(
        (n - rank + 1) * comb(n + rank - 2, rank - 1) // n
        for rank in range(1, bound)
    )


@cache
def last_at_least(n, bound):
    if bound > n:
        return 0
    return catalan(n) - sum(
        catalan(rank - 1) * catalan(n - rank) for rank in range(1, bound)
    )


@cache
def unrestricted(n, first, last):
    if first > n or last > n:
        return 0
    if first == 1:
        return last_at_least(n, last)
    if last == 1:
        return first_at_least(n, first)
    excludes_low_first = 0
    for right in range(min(n - 1, first - 1)):
        left = n - 1 - right
        low_first = catalan(left) - first_at_least(left, first - right)
        excludes_low_first += low_first * (last_at_least(right, last) if right else 1)
    return last_at_least(n, last) - excludes_low_first


def survival_count(n, d):
    if d > n:
        return 0
    jump = n - d

    @cache
    def bounded(size, first, last):
        if first > size or last > size:
            return 0
        if size <= jump + 1:
            return unrestricted(size, first, last)
        count = 0
        for right in range(size):
            left = size - 1 - right
            right_count = bounded(right, max(1, size - jump), last) if right else 1
            if right_count:
                left_count = bounded(left, max(1, first - right),
                                     max(1, left + 1 - jump)) if left else 1
                count += left_count * right_count
        return count
    return bounded(n, 1, 1)


def avoids_132(perm):
    return not any(perm[i] < perm[k] < perm[j]
                   for i in range(len(perm) - 2)
                   for j in range(i + 1, len(perm) - 1)
                   for k in range(j + 1, len(perm)))


def brute(n):
    return [perm for perm in permutations(range(1, n + 1)) if avoids_132(perm)]


def brute_checks(max_n):
    for n in range(1, max_n + 1):
        perms = brute(n)
        assert len(perms) == catalan(n), n
        histogram = Counter(
            n - max((abs(a - b) for a, b in zip(p, p[1:])), default=0)
            for p in perms
        )
        for d in range(n + 2):
            expected = sum(count for deficit, count in histogram.items() if deficit >= d)
            assert survival_count(n, d) == expected, (n, d)
        for f in range(1, n + 2):
            for l in range(1, n + 2):
                assert unrestricted(n, f, l) == sum(p[0] >= f and p[-1] >= l for p in perms), (n, f, l)


def first_rank_count(size, rank):
    if size == 0:
        return int(rank == 1)
    if rank > size:
        return 0
    return (size - rank + 1) * comb(size + rank - 2, rank - 1) // size


def convolve(a, b, degree):
    return [sum(a[j] * b[i-j] for j in range(i+1)) for i in range(degree+1)]


def mixed_endpoints(max_d):
    """Return the spine loss law and the joint endpoint probabilities of a mixed fringe."""
    b = [Fraction(catalan(k), 2 * 4**k) for k in range(max_d + 1)]
    g = [Fraction(0)] * (max_d + 1)
    for f in range(1, max_d + 1):
        numerator = b[0] * int(f == 1) / 2
        numerator += sum(b[r] * (int(f-r == 1) + g[f-r]) / 2 for r in range(1, f))
        g[f] = numerator / (1 - b[0]/2)

    def joint(f, l):
        count = Fraction(first_rank_count(l-1, f), 4**l)
        for r in range(l, f):
            right = Fraction(catalan(l-1) * catalan(r-l), 2 * 4**r)
            count += right * (int(f-r == 1) + g[f-r]) / 2
        return count

    return b, g, joint


def limiting_survival(max_d):
    """Return exact survival probabilities using the mixed fringe representation."""
    degree = max_d - 1
    b, g, joint = mixed_endpoints(max_d)

    def residual_survival(h):
        last_survives = Fraction(1) - sum(b[:h-1])
        both_survive = last_survives
        for f in range(1, h-1):
            first_and_last = g[f] - sum(joint(f, l) for l in range(1, h))
            both_survive -= first_and_last * sum(b[:h-1-f])
        return both_survive

    residual = [Fraction(0)] + [residual_survival(h) - residual_survival(h+1)
                                for h in range(1, degree+1)]
    mass = [value/2 for value in convolve(b, g, degree)]
    power = b
    for m in range(1, degree+1):
        product = convolve(power, residual, degree)
        for i in range(m-1, degree+1):
            mass[i] += product[i-(m-1)] / 2**(m+1)
        power = convolve(power, b, degree)
    return [1 - sum(mass[:d]) for d in range(1, max_d+1)]


def spine_survival(max_d):
    """Check the same values by recursing over one step of the limiting spine."""
    b, g, joint = mixed_endpoints(max_d)

    @cache
    def survival(d, h):
        last_survives = Fraction(1) - sum(b[:h-1])
        if d <= 1:
            # Half of final fringes at the first left step are empty, with last rank infinite.
            return (1 + last_survives) / 2
        # The right-giant contribution, including the entire range d-k-1 <= 1.
        right = sum(b[k] * survival(d-k-1, h) for k in range(d-2))
        right += (1 - sum(b[:d-2])) * survival(1, h)
        left_nonempty = last_survives
        for f in range(1, d):
            left_nonempty -= g[f] - sum(joint(f, l) for l in range(1, h))
        return right/2 + left_nonempty/4 + survival(d-1, d)/4

    return [survival(d, 1) for d in range(1, max_d+1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--small", action="store_true")
    modes.add_argument("--full", action="store_true")
    parser.add_argument("--table", action="store_true", help="emit an exact finite survival TSV")
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O or PYTHONOPTIMIZE')
    brute_to = 8 if args.full else 5
    brute_checks(brute_to)
    sizes = (8, 16, 32, 64, 128, 256, 512, 1024, 2048) if args.full else (8, 16)
    limit = limiting_survival(6)
    assert limiting_survival(12) == spine_survival(12)
    assert limit[0] == 1
    # D=1 comes from two disjoint events in the spine construction.
    one = Fraction(1, 2)*Fraction(1, 2)*Fraction(1, 3)
    one += Fraction(1, 4)*Fraction(1, 2)*Fraction(1, 2)
    assert limit[1] == 1 - one == Fraction(41, 48)
    if args.table:
        writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        writer.writerow(("n", "d", "surviving", "Catalan"))
        for n in sizes:
            for d in range(1, 7):
                writer.writerow((n, d, survival_count(n, d), catalan(n)))
        return
    print(f"All thresholds and endpoint inequalities match brute force for n=1..{brute_to}.")
    for n in sizes:
        probabilities = [survival_count(n, d) / catalan(n) for d in range(1, 7)]
        print(f"n={n}: " + " ".join(f"{p:.10f}" for p in probabilities))
    print("Two exact limiting-law calculations agree for d=1..12.")
    print("Exact limiting survival, d=1..6: " + " ".join(map(str, limit)))
    print("Decimal limiting survival: " + " ".join(f"{float(p):.12f}" for p in limit))


if __name__ == "__main__":
    main()
