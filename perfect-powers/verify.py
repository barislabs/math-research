"""Finite arithmetic cross-checks for the written perfect-power tuple argument."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import gcd, prod


@cache
def factorisation(value):
    factors = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            value //= divisor
        divisor += 1
    if value > 1:
        factors[value] = 1
    return factors


@cache
def square_and_squarefree_parts(value):
    factors = factorisation(value)
    root = prod(prime ** (exponent // 2) for prime, exponent in factors.items())
    squarefree = prod(prime for prime, exponent in factors.items() if exponent % 2)
    assert root * root * squarefree == value
    return root, squarefree


def increasing_partitions(total, length, minimum=0):
    if length == 1:
        if total >= minimum:
            yield (total,)
        return
    for first in range(minimum, total // length + 1):
        for remaining in increasing_partitions(total - first, length - 1, first):
            yield (first, *remaining)


def check_prime_patterns():
    count = 0
    for d in range(4, 10):
        k = d - 1
        expected = {(1,) * (k - 1) + (2,), (0,) + (1,) * (k - 2) + (3,)}
        for valuation in range(1, 5):
            equality = set()
            for entries in increasing_partitions(d * valuation, k):
                count += 1
                half_sum = sum(entry // 2 for entry in entries)
                assert half_sum >= valuation
                if half_sum == valuation:
                    equality.add(entries)
            assert equality == (expected if valuation == 1 else set())
    assert sum(entry // 2 for entry in (3, 3)) == 2  # d=3 has an extra equality case.
    print(f"Checked {count:,} prime exponent patterns, with d=3 as a boundary check")


def check_regrouping(values, target_root):
    positions = [factorisation(value) for value in values]
    parts = [square_and_squarefree_parts(value) for value in values]
    square_roots = [root for root, _ in parts]
    remainders = [remainder for _, remainder in parts]
    common_factors = prod(gcd(root, remainder) for root, remainder in parts)
    excess, residue = divmod(prod(square_roots), target_root)
    assert residue == 0
    assigned = [1] * len(values)
    types = set()

    for prime, valuation in factorisation(target_root).items():
        entries = [position.get(prime, 0) for position in positions]
        assert sum(entries) == (len(values) + 1) * valuation
        half_sum = sum(entry // 2 for entry in entries)
        if half_sum > valuation:
            types.add("excess")
            assert excess % prime == 0
        elif 3 in entries:
            types.add("cube and omission")
            assert common_factors % prime == 0
        else:
            types.add("one square")
            assert entries.count(2) == 1
            assigned[entries.index(2)] *= prime

    for index, remainder in enumerate(remainders):
        assert square_roots[index] % assigned[index] == 0
        other_factors = prod(factor for j, factor in enumerate(assigned) if j != index)
        leftover, residue = divmod(remainder, other_factors)
        assert residue == 0 and (excess * common_factors) % leftover == 0
    return types


def check_removal_sets(d, n):
    k = d - 1
    scale = 2
    cutoff_reciprocal = 16
    common_limit = 2
    product_factor_limit = 1
    while (product_factor_limit + 1) ** d <= n * scale**d:
        product_factor_limit += 1
    multiplication_table = {
        prod(factors)
        for factors in combinations_with_replacement(range(1, product_factor_limit + 1), k - 1)
    }
    multiplier_bound = (scale * common_limit) ** k
    fourth_remainders = {
        value * multiplier
        for value in multiplication_table
        for multiplier in range(1, multiplier_bound + 1)
    }
    removed = [set() for _ in range(4)]
    for value in range(1, n + 1):
        root, squarefree = square_and_squarefree_parts(value)
        scaled_root_to_d = (root * scale ** (k - 1)) ** d
        if root**d >= scale**d * value:
            removed[0].add(value)
        if cutoff_reciprocal * value <= n and scaled_root_to_d >= value:
            removed[1].add(value)
        if cutoff_reciprocal * scaled_root_to_d >= n and gcd(root, squarefree) > common_limit:
            removed[2].add(value)
        if root <= product_factor_limit and squarefree in fourth_remainders:
            removed[3].add(value)

    powers = {}
    base = 1
    while base**d <= n**k:
        powers[base**d] = base
        base += 1
    covered_earlier = set().union(*removed[:3])
    counts = Counter()
    for values in combinations_with_replacement(range(1, n + 1), k):
        root = powers.get(prod(values))
        if root is None:
            continue
        counts["solutions"] += 1
        if len(set(values)) < k:
            counts["with repeats"] += 1
        types = check_regrouping(values, root)
        if set(values).isdisjoint(covered_earlier):
            assert set(values) <= removed[3]
            counts["fourth removal"] += 1
            counts.update(types)
    print(f"d={d}, n={n}: {dict(counts)}; removal sizes {[len(group) for group in removed]}")
    return counts


if __name__ == "__main__":
    check_prime_patterns()
    assert check_regrouping((4, 8, 8), 4) == {"excess"}
    assert check_regrouping((45, 120, 150), 30) == {"one square", "cube and omission"}
    assert check_regrouping((1, 1, 1), 1) == set()
    four = check_removal_sets(4, 160)
    assert four["fourth removal"] > 0 and four["cube and omission"] > 0
    check_removal_sets(5, 28)
    check_removal_sets(6, 18)
