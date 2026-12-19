"""Check the finite cases in the Borade–Mayle base classification."""

from math import gcd, isqrt


SMALL_BASE_LIMIT = 6400

EXCEPTIONAL = {
    2: (2, (4,)),
    4: (2, (8,)),
    6: (4, (16, 9)),
    10: (4, (16, 5)),
    12: (3, (32, 3)),
    20: (4, (128, 25)),
    28: (4, (128, 49)),
    42: (6, (64, 9, 49)),
    60: (4, (128, 25, 9)),
}

ALTERNATIVE = {
    54: (19, ((3, 1),)),
    66: (31, ((3, 1), (11, 3))),
    130: (79, ((5, 2), (13, 1))),
    170: (111, ((5, 1), (17, 3))),
}


def distinct_odd_primes(n):
    while n % 2 == 0:
        n //= 2
    factors = []
    trial = 3
    while trial * trial <= n:
        if n % trial == 0:
            factors.append(trial)
            while n % trial == 0:
                n //= trial
        trial += 2
    if n > 1:
        factors.append(n)
    return tuple(factors)


def verify():
    if not __debug__:
        raise SystemExit("Checks require assertions. Run Python without -O or -OO.")
    regular_count = 0
    unresolved = set()
    for base in range(2, SMALL_BASE_LIMIT, 2):
        if base % 8 == 0:
            continue
        lower = isqrt(base) + 1
        upper = isqrt(2 * base - 1)
        if any(gcd(base, b) == 1 for b in range(lower, upper + 1)):
            regular_count += 1
        else:
            unresolved.add(base)

    assert EXCEPTIONAL.keys().isdisjoint(ALTERNATIVE)
    assert unresolved == EXCEPTIONAL.keys() | ALTERNATIVE.keys(), unresolved

    for base, (digit, roots) in ALTERNATIVE.items():
        target = digit * (1 - base)
        assert 1 <= digit < base and target % 8 == 1
        assert tuple(p for p, _ in roots) == distinct_odd_primes(base)
        assert all(1 <= root < p and (root * root - target) % p == 0 for p, root in roots)

    for base, (length, moduli) in EXCEPTIONAL.items():
        assert all(base**length % m == 0 for m in moduli)
        square_residues = [(m, {x * x % m for x in range(m)}) for m in moduli]
        for digit in range(1, base):
            target = digit * (1 - base)
            assert any(target % m not in residues for m, residues in square_residues), (base, digit)

    print(f"Verified {regular_count} interval bases, {len(ALTERNATIVE)} alternative witnesses, "
          f"and {len(EXCEPTIONAL)} exceptional bases below {SMALL_BASE_LIMIT}.")


if __name__ == "__main__":
    verify()
