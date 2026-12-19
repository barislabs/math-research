"""Independent finite checks for the claims in Short-v2.md."""

from functools import cache

from search_compositions import compositions, greedy_ranks, strict_valley


def split_at_maximum(host, maximum):
    gaps = [[]]
    for part in host:
        if part == maximum:
            gaps.append([])
        else:
            gaps[-1].append(part)
    return gaps


@cache
def extreme_polynomial(a, maximum, counts):
    host = ((a,) * counts[0]
            + tuple(part for count in counts[1:] for part in (maximum,) + (a,) * count))
    return greedy_ranks(host)


def compare(a, b):
    assert len(a) == len(b)
    return all(x <= y for x, y in zip(a, b))


def verify_boundaries():
    count = 0
    for weight in range(1, 21):
        for w in compositions(weight):
            maximum = max(w)
            remainder = weight - maximum
            offset = remainder - maximum
            if maximum < 3 or offset not in (4, 5):
                continue
            a = greedy_ranks(w)
            assert strict_valley(a) is None, (w, a)
            first = a[remainder - 1] - a[remainder - 2]
            second = a[remainder] - a[remainder - 1]
            assert first >= 0 or offset == 5 and second <= 0, (w, a)
            count += 1
    return count


def allowed_pairs(values, limit):
    if len(values) == 2:
        yield tuple(sorted(values))
    elif len(values) == 1:
        part, = values
        yield from ((a, part) for a in range(1, part))
        yield from ((part, maximum) for maximum in range(part + 1, limit + 1))


def verify_extrema():
    count = binary = 0
    fingerprints = {}
    gap_profiles = {}
    limit = 16
    for weight in range(1, limit + 1):
        for w in compositions(weight):
            maximum = max(w)
            actual = greedy_ranks(w)
            if maximum >= 2:
                gaps = split_at_maximum(w, maximum)
                r = len(gaps) - 1
                remainder = weight - r * maximum
                minimal = extreme_polynomial(1, maximum, (remainder,) + (0,) * r)
                assert compare(minimal, actual), (w, actual)
                nonempty = [gap for gap in gaps if gap]
                equal = (len(nonempty) <= 1
                         and all(len(gap) == 1 or max(gap) == 1 for gap in nonempty))
                assert (minimal == actual) == equal, (w, actual)
                count += 1

            for a, bound in allowed_pairs(set(w), limit):
                lengths = tuple(map(len, split_at_maximum(w, bound)))
                short, long_count = divmod(sum(lengths), len(lengths))
                balanced = (short + 1,) * long_count + (short,) * (len(lengths) - long_count)
                highest = extreme_polynomial(a, bound, balanced)
                lowest = extreme_polynomial(a, bound, (sum(lengths),) + (0,) * (len(lengths) - 1))
                assert compare(lowest, actual) and compare(actual, highest), (w, actual)
                canonical = []
                for length in lengths:
                    canonical.extend((0, 0) if a == 1 and length == bound else (length,))
                fingerprint = tuple(sorted(canonical))
                key = (a, bound, tuple(actual))
                assert fingerprints.setdefault(key, fingerprint) == fingerprint, (w, actual)
                key = (a, bound, fingerprint)
                assert gap_profiles.setdefault(key, actual) == actual, (w, actual)
                binary += 1
    return count, binary


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    boundaries = verify_boundaries()
    minima, binary = verify_extrema()
    print(f'{boundaries} exact boundary checks through weight 20')
    print(f'{minima} minimum and equality checks through weight 16')
    print(f'{binary} two-valued extremality and rank-equivalence checks through weight 16')
