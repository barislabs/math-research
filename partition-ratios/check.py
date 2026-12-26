"""Exact coefficient checks for the two partition ratios. All output goes to stdout."""

import argparse
import csv
from decimal import Decimal
import sys

TYPES = {
    "P_ed_ou": ("ed", "ou", 1, False),
    "P_ou_ed": ("ou", "ed", 1, False),
    "Q_od_eu": ("od", "eu", 2, True),
    "Q_eu_od": ("eu", "od", 2, False),
}


def eligible(k, part_type):
    return k % 2 == (part_type[0] == "o")


def coefficient_series(limit, upper, lower, smallest, empty_lower):
    """Move the cut upward, adding the term for each exact largest lower part."""
    current = [1] + [0] * limit
    for k in range(smallest, limit + 1):
        if eligible(k, upper):
            indices = range(limit, k - 1, -1) if upper[1] == "d" else range(k, limit + 1)
            for i in indices:
                current[i] += current[i - k]

    counts = current.copy() if empty_lower else [0] * (limit + 1)
    for k in range(smallest, limit + 1):
        if eligible(k, upper):
            indices = range(k, limit + 1) if upper[1] == "d" else range(limit, k - 1, -1)
            for i in indices:
                current[i] -= current[i - k]
        else:
            assert eligible(k, lower)
            indices = range(limit, k - 1, -1) if lower[1] == "d" else range(k, limit + 1)
            for i in indices:
                contribution = current[i - k]
                current[i] += contribution
                counts[i] += contribution
    return counts


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for k in range(minimum, n + 1):
        for remainder in partitions(n - k, k):
            yield (k,) + remainder


def valid(parts, part_type):
    return (all(eligible(k, part_type) for k in parts)
            and (part_type[1] == "u" or len(set(parts)) == len(parts)))


def brute(n, upper, lower, smallest, empty_lower):
    return sum(
        1
        for parts in partitions(n, smallest)
        for cut in range(0 if empty_lower else 1, len(parts) + 1)
        if (not cut or cut == len(parts) or parts[cut - 1] < parts[cut])
        and valid(parts[:cut], lower) and valid(parts[cut:], upper)
    )


def q_cut_five(n):
    """The even part of the upper partition uses parts 6, 8, 10, ..."""
    weight = 5 if n % 2 else 8
    if n < weight:
        return 0
    target = n - weight
    coefficients = [1] + [0] * target
    for k in range(6, target + 1, 2):
        for i in range(k, target + 1):
            coefficients[i] += coefficients[i - k]
    return coefficients[target]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--small", action="store_true")
    modes.add_argument("--full", action="store_true")
    parser.add_argument("--table", action="store_true", help="emit exact coefficients as TSV")
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O or PYTHONOPTIMIZE')
    limit = 1300 if args.full else 20
    data = {key: coefficient_series(limit, *kind) for key, kind in TYPES.items()}
    for key, kind in TYPES.items():
        for n in range(21):
            assert data[key][n] == brute(n, *kind), (key, n)
    if args.table:
        writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        writer.writerow(["n", *TYPES])
        writer.writerows((n, *(data[key][n] for key in TYPES)) for n in range(limit + 1))
        return

    print("Four exact coefficient series match brute enumeration for every n=0..20.")
    if args.full:
        print("Computed all four series through n=1300.")
        for n in (400, 401, 800, 801, 1200, 1201, 1299, 1300):
            p = Decimal(data["P_ed_ou"][n]) / data["P_ou_ed"][n]
            q = Decimal(data["Q_od_eu"][n]) / data["Q_eu_od"][n]
            quarter = Decimal(n).sqrt().sqrt()
            p_scale = quarter ** 3
            q_scale = quarter ** (3 if n % 2 else 5)
            print(f"n={n} P={p:.9f} Q={q:.9f} scaled_P={p/p_scale:.9f} scaled_Q={q/q_scale:.9f}")
        print(f"Q denominator, k=5 cut at n=400 and 401: {q_cut_five(400)}, {q_cut_five(401)}")


if __name__ == "__main__":
    main()
