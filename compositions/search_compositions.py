"""Exact counts and adversarial search for Vatter's Conjecture 2.6."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import accumulate, product
from math import prod
from random import Random


def brute_ranks(host):
    words = {
        tuple(part for part in choices if part)
        for choices in product(*(range(cap + 1) for cap in host))
    }
    counts = Counter(map(sum, words))
    return [counts[rank] for rank in range(sum(host) + 1)]


def greedy_ranks(host):
    """Count each word by the first position of its greedy embedding."""
    suffixes = [[1]]
    weight = 0
    for start in range(len(host) - 1, -1, -1):
        weight += host[start]
        coefficients = [1] + [0] * weight
        record = 0
        for index in range(start, len(host)):
            suffix = suffixes[len(host) - index - 1]
            for first in range(record + 1, host[index] + 1):
                for degree, coefficient in enumerate(suffix, first):
                    coefficients[degree] += coefficient
            record = max(record, host[index])
        suffixes.append(coefficients)
    return suffixes[-1]


def ranks(host):
    """Evaluate the maximum-part recurrence with exact packed coefficients."""
    width = max(1, (prod(part + 1 for part in host).bit_length() + 7) // 8)
    stride = 8 * width
    base = 1 << stride
    intervals = {}

    def evaluate(start, stop):
        if start == stop:
            return 1
        index = max(range(start, stop), key=host.__getitem__)
        maximum = host[index]
        if maximum not in intervals:
            intervals[maximum] = ((1 << (stride * (maximum + 1))) - base) // (base - 1)
        left = evaluate(start, index)
        right = evaluate(index + 1, stop)
        return left + right + (intervals[maximum] - 1) * left * right

    packed = evaluate(0, len(host)).to_bytes(width * (1 + sum(host)), 'little')
    return [int.from_bytes(packed[i:i + width], 'little') for i in range(0, len(packed), width)]


def length_layers(host):
    """Return rank counts by length, using a second packed polynomial variable."""
    degree = sum(host)
    width = max(1, (prod(part + 1 for part in host).bit_length() + 7) // 8)
    stride = 8 * width
    base = 1 << stride
    intervals = {}

    def evaluate(start, stop):
        if start == stop:
            return 1
        index = max(range(start, stop), key=host.__getitem__)
        maximum = host[index]
        if maximum not in intervals:
            interval = ((1 << (stride * (maximum + 1))) - base) // (base - 1)
            intervals[maximum] = interval << (stride * (degree + 1))
        left = evaluate(start, index)
        right = evaluate(index + 1, stop)
        return left + right + (intervals[maximum] - 1) * left * right

    packed = evaluate(0, len(host)).to_bytes(width * (degree + 1) * (len(host) + 1), 'little')
    digits = [int.from_bytes(packed[k:k + width], 'little') for k in range(0, len(packed), width)]
    return [digits[k:k + degree + 1] for k in range(0, len(digits), degree + 1)]


def greedy_layers(host):
    """Independent exact layer counts, grouped by the first matched part."""
    weights = sum(host) + 1
    tables = [[[1] + [0] * (weights - 1)]]
    for start in range(len(host) - 1, -1, -1):
        layers = [[0] * weights for _ in range(len(host) - start + 1)]
        layers[0][0] = 1
        record = 0
        for index in range(start, len(host)):
            suffix = tables[len(host) - index - 1]
            for first in range(record + 1, host[index] + 1):
                for length, row in enumerate(suffix, 1):
                    for degree in range(first, weights):
                        layers[length][degree] += row[degree - first]
            record = max(record, host[index])
        tables.append(layers)
    return tables[-1]


def strict_valley(coefficients):
    fall = None
    for rank, (previous, current) in enumerate(zip(coefficients, coefficients[1:]), 1):
        if current < previous:
            fall = rank
        elif current > previous and fall is not None:
            return (fall, rank)
    return None


def gap_host(gaps, maximum):
    host = [1] * gaps[0]
    for gap in gaps[1:]:
        host.append(maximum)
        host.extend([1] * gap)
    return tuple(host)


def gap_ranks(gaps, maximum):
    """Use the product across occurrences of the maximum in a two-valued host."""
    ones = sum(gaps)
    large = len(gaps) - 1
    degree = ones + large * maximum
    bound = (1 << ones) * (maximum + 1)**large
    width = max(1, (bound.bit_length() + 7) // 8)
    stride = 8 * width
    base = 1 << stride
    maximum_interval = ((1 << (stride * (maximum + 1))) - base) // (base - 1)
    transformed = 1
    for gap in gaps:
        gap_interval = ((1 << (stride * (gap + 1))) - 1) // (base - 1)
        transformed *= 1 + (maximum_interval - 1) * gap_interval
    packed, remainder = divmod(transformed - 1, maximum_interval - 1)
    assert remainder == 0
    digits = packed.to_bytes(width * (degree + 1), 'little')
    return [int.from_bytes(digits[i:i + width], 'little') for i in range(0, len(digits), width)]


def compositions(weight):
    if weight == 0:
        yield ()
    for first in range(1, weight + 1):
        for rest in compositions(weight - first):
            yield (first, *rest)


def validate():
    assert ranks(()) == [1]
    assert ranks((1, 2)) == [1, 1, 2, 1]
    assert ranks((2, 1, 3)) == [1, 1, 2, 4, 4, 3, 1]
    hosts = (host for size in range(11) for host in compositions(size))
    total = 0
    for host in hosts:
        counts = ranks(host)
        assert counts == greedy_ranks(host) == brute_ranks(host), host
        assert counts == ranks(host[::-1]), host
        assert strict_valley(counts) is None, host
        for maximum in set(host) - {1}:
            if all(part in (1, maximum) for part in host):
                gaps = [0]
                for part in host:
                    if part == 1:
                        gaps[-1] += 1
                    else:
                        gaps.append(0)
                assert counts == gap_ranks(gaps, maximum), (host, gaps, maximum)
        total += 1
    print(f'{total} exact agreement checks', flush=True)
    host = (2, 13, 3, 14, 2, 14, 2, 14, 2)
    layers = length_layers(host)
    assert layers == greedy_layers(host)
    assert ranks(host) == list(map(sum, zip(*layers)))
    shorter, longer = [list(accumulate(row)) for row in layers[-2:]]
    assert (shorter[21], shorter[22], longer[21], longer[22]) == (84043, 116345, 36971, 51178)
    assert longer[22] * shorter[21] - longer[21] * shorter[22] == -238341
    print('Independent length-layer counts agree at the cumulative-ratio obstruction', flush=True)


def check_dominance(limit):
    total = 0
    for weight in range(1, limit + 1):
        for host in compositions(weight):
            maximum = max(host)
            remainder = weight - maximum
            if remainder > maximum + 5:
                continue
            a = ranks(host)
            assert strict_valley(a) is None, (host, a)
            if maximum > 1 and remainder == maximum + 4:
                assert a[remainder - 1] >= a[remainder - 2], (host, a)
            if maximum > 1 and remainder == maximum + 5:
                assert (a[remainder - 1] >= a[remainder - 2]
                        or a[remainder] <= a[remainder - 1]), (host, a)
            total += 1
    print(f'{total} largest-part range checks through weight {limit}', flush=True)


def sample_hosts(random, count):
    for index in range(count):
        length = random.randrange(8, 41)
        limit = random.choice([2, 3, 4, 6, 10, 15, 25, 45])
        style = index % 5
        if style == 0:
            yield tuple(random.randint(1, limit) for _ in range(length))
        elif style == 1:
            values = [1, random.randint(1, limit), limit]
            yield tuple(random.choice(values) for _ in range(length))
        elif style == 2:
            yield tuple(1 if random.random() < 0.8 else limit for _ in range(length))
        elif style == 3:
            blocks = [tuple(sorted(random.choices(range(1, limit + 1), k=random.randrange(2, 8))))
                      for _ in range(random.randrange(3, 8))]
            yield tuple(part for block in blocks for part in block)
        else:
            block = tuple(random.randint(1, limit) for _ in range(random.randrange(3, 9)))
            yield (block * random.randrange(3, 8)) + block[::-1]


def search(seed, count):
    random = Random(seed)
    for trial, host in enumerate(sample_hosts(random, count), 1):
        coefficients = ranks(host)
        valley = strict_valley(coefficients)
        if valley is not None:
            assert coefficients == greedy_ranks(host)
            print('verified valley', trial, host, valley, coefficients, flush=True)
            return
    print(f'{count} hosts tested, no valleys', flush=True)


def search_gaps(seed, count):
    random = Random(seed)
    for trial in range(1, count + 1):
        segment_count = random.randrange(3, 18)
        short = random.randrange(1, 7)
        long = random.randrange(7, 85)
        maximum = random.choice([2, 2, 3, 4, 5, 6, 8, 12, 16, 24])
        gaps = [random.choice([0, 1, short, long, random.randrange(long)])
                for _ in range(segment_count)]
        coefficients = gap_ranks(gaps, maximum)
        valley = strict_valley(coefficients)
        if valley is not None:
            host = gap_host(gaps, maximum)
            assert coefficients == greedy_ranks(host)
            print('verified gap valley', trial, maximum, gaps, valley, coefficients, flush=True)
            return
    print(f'{count} gap hosts tested, no valleys', flush=True)


def convolve(a, b):
    width = max(1, ((sum(a) * sum(b)).bit_length() + 7) // 8)
    left = int.from_bytes(b''.join(c.to_bytes(width, 'little') for c in a), 'little')
    right = int.from_bytes(b''.join(c.to_bytes(width, 'little') for c in b), 'little')
    packed = (left * right).to_bytes(width * (len(a) + len(b) - 1), 'little')
    return [int.from_bytes(packed[i:i + width], 'little') for i in range(0, len(packed), width)]


def peak_sweep(left, right):
    """Test every maximum in the central-rank range for the given arms."""
    lo = max((*left, *right), default=1)
    hi = sum(left) + sum(right) - 1
    if hi < lo:
        return None, 0
    a, b = ranks(left), ranks(right)
    p = convolve(a, b)
    if strict_valley(p) is not None:
        for maximum in range(lo, hi + 1):
            if strict_valley(ranks((*left, maximum, *right))) is not None:
                return maximum, maximum - lo + 1
        return None, hi - lo + 1

    peak = p.index(max(p))
    ascending, reverse_tail = p[:peak + 1], p[peak:][::-1]
    width = hi - lo + 1
    full_mask = (1 << width) - 1
    past_decline = 0

    def at(coefficients, rank):
        return coefficients[rank] if 0 <= rank < len(coefficients) else 0

    def superlevel(threshold, rank, includes_equal):
        if threshold < 0 or threshold == 0 and includes_equal:
            return full_mask
        bisect = bisect_left if includes_equal else bisect_right
        first = bisect(ascending, threshold)
        last = len(p) - 1 - bisect(reverse_tail, threshold)
        if first > peak or last < peak:
            return 0
        low_bit = max(0, rank - 1 - last - lo)
        high_bit = min(width - 1, rank - 1 - first - lo)
        if low_bit > high_bit:
            return 0
        return ((1 << (high_bit - low_bit + 1)) - 1) << low_bit

    for rank in range(1, len(p)):
        threshold = (2 * p[rank - 1] - p[rank] + at(a, rank) - at(a, rank - 1)
                     + at(b, rank) - at(b, rank - 1))
        recovery = past_decline & (full_mask ^ superlevel(threshold, rank, True))
        if recovery:
            maximum = lo + (recovery & -recovery).bit_length() - 1
            return maximum, hi - lo + 1
        past_decline |= superlevel(threshold, rank, False)
    return None, hi - lo + 1


def search_peaks(seed, count):
    random = Random(seed)
    covered = 0
    for arms in sample_hosts(random, count):
        split = random.randrange(len(arms) + 1)
        left, right = arms[:split], arms[split:]
        maximum, cases = peak_sweep(left, right)
        covered += cases
        if maximum is not None:
            host = (*left, maximum, *right)
            coefficients = greedy_ranks(host)
            valley = strict_valley(coefficients)
            assert valley is not None and coefficients == ranks(host), host
            print('verified valley', host, valley, coefficients, flush=True)
            return
    print(f'{count} arm pairs, {covered} maximum-part placements, no valleys', flush=True)


def enumerate_polynomials(limit, capacity):
    """Deduplicate rank polynomials and keep the least maximum part realising each."""
    width = (limit + 8) // 8
    stride = 8 * width
    base = 1 << stride
    previous = [{1: 0}]

    def recover(weight, polynomial):
        if weight == 0:
            return ()
        maximum = previous[weight][polynomial]
        factor = ((1 << (stride * (maximum + 1))) - base) // (base - 1) - 1
        for left_weight in range((weight - maximum) // 2 + 1):
            right_weight = weight - maximum - left_weight
            for left, bound in previous[left_weight].items():
                if bound <= maximum:
                    right, remainder = divmod(polynomial - left, 1 + factor * left)
                    if remainder == 0 and previous[right_weight].get(right, maximum + 1) <= maximum:
                        return (*recover(left_weight, left), maximum, *recover(right_weight, right))
        raise ArithmeticError('No realising host was recovered')

    total = 1
    for weight in range(1, limit + 1):
        current = {}
        for maximum in range(1, weight + 1):
            factor = ((1 << (stride * (maximum + 1))) - base) // (base - 1) - 1
            remainder = weight - maximum
            for left_weight in range(remainder // 2 + 1):
                right_weight = remainder - left_weight
                left = [poly for poly, bound in previous[left_weight].items() if bound <= maximum]
                right = [poly for poly, bound in previous[right_weight].items() if bound <= maximum]
                for index, a in enumerate(left):
                    for j in range(index if left_weight == right_weight else 0, len(right)):
                        b = right[j]
                        value = a + b + factor * a * b
                        if value not in current:
                            packed = value.to_bytes(width * (weight + 1), 'little')
                            coefficients = [int.from_bytes(packed[k:k + width], 'little')
                                            for k in range(0, len(packed), width)]
                            valley = strict_valley(coefficients)
                            if valley is not None:
                                host = (*recover(left_weight, a), maximum, *recover(right_weight, b))
                                assert coefficients == greedy_ranks(host)
                                print('verified valley', host, valley, coefficients, flush=True)
                                return
                            current[value] = maximum
                            if len(current) + total > capacity:
                                print(f'memory budget reached at incomplete weight {weight}', flush=True)
                                return
        previous.append(current)
        total += len(current)
        print(f'{weight}: {len(current)} polynomials, {total} cumulative', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=2616286)
    parser.add_argument('--count', type=int, default=100_000)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--gaps', action='store_true')
    parser.add_argument('--peaks', action='store_true')
    parser.add_argument('--check-dominance', type=int, metavar='MAX_WEIGHT')
    parser.add_argument('--enumerate-polynomials', type=int, metavar='MAX_WEIGHT')
    parser.add_argument('--capacity', type=int, default=300_000)
    args = parser.parse_args()
    if args.check:
        validate()
    elif args.check_dominance is not None:
        check_dominance(args.check_dominance)
    elif args.enumerate_polynomials is not None:
        enumerate_polynomials(args.enumerate_polynomials, args.capacity)
    elif args.gaps:
        search_gaps(args.seed, args.count)
    elif args.peaks:
        search_peaks(args.seed, args.count)
    else:
        search(args.seed, args.count)
