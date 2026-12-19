"""Finite checks of the rotation and weighted-forest steps in Sharp.md."""

from collections import Counter
from itertools import accumulate, product
from math import prod


def check_rotations():
    for slots in range(1, 7):
        successful = 0
        for choices in product(range(slots), repeat=slots):
            occupancies = Counter(choices)
            differences = [occupancies[bin_index] - 1 for bin_index in range(slots)]
            partial_sums = [0, *accumulate(differences)]
            pivot = max(range(slots), key=partial_sums.__getitem__)
            assert max(accumulate(differences[pivot:] + differences[:pivot])) == 0
            successful += max(partial_sums) == 0
        assert slots * successful >= slots**slots
        print(f"rotation length {slots}: {successful:,} of {slots**slots:,} samples pass")


def component(colours, edges, start):
    adjacent = [[] for _ in range(colours)]
    for first, second in edges:
        adjacent[first].append(second)
        adjacent[second].append(first)
    reached = {start}
    pending = [start]
    while pending:
        for neighbour in adjacent[pending.pop()]:
            if neighbour not in reached:
                reached.add(neighbour)
                pending.append(neighbour)
    return reached


def check_forests(colours, bins):
    origins = tuple(range(colours)) * 2
    weights = tuple((1 << (bin_index + 4)) + slot for slot, bin_index in enumerate(bins))
    order = sorted(range(len(bins)), key=bins.__getitem__, reverse=True)
    multiplicities = Counter()
    record_bounds = {}
    for destinations in product(range(colours), repeat=len(bins)):
        kept = []
        for slot in order:
            graph = [(origins[edge], destinations[edge]) for edge in kept]
            if destinations[slot] not in component(colours, graph, origins[slot]):
                kept.append(slot)

        record = tuple((slot, destinations[slot], bins[slot]) for slot in kept)
        multiplicities[record] += 1
        choices = []
        for slot, destination in enumerate(destinations):
            if slot in kept:
                continue
            truncated = [
                (origins[edge], destinations[edge]) for edge in kept if bins[edge] >= bins[slot]
            ]
            reachable = component(colours, truncated, origins[slot])
            assert destination in reachable
            choices.append(len(reachable))
        record_bounds[record] = prod(choices)

        for edge in kept:
            other_edges = [(origins[f], destinations[f]) for f in kept if f != edge]
            side = component(colours, other_edges, origins[edge])
            assert destinations[edge] not in side
            assert all((first in side) == (second in side) for first, second in other_edges)
            change = sum(
                ((new in side) - (old in side)) * weight
                for old, new, weight in zip(origins, destinations, weights)
            )
            non_kept_change = sum(
                ((destinations[slot] in side) - (origin in side)) * weights[slot]
                for slot, origin in enumerate(origins)
                if slot not in kept
            )
            assert change == non_kept_change - weights[edge]

    assert all(count <= record_bounds[record] for record, count in multiplicities.items())
    print(f"{colours} colours: {sum(multiplicities.values()):,} assignments, {len(multiplicities):,} forest records")


if __name__ == "__main__":
    check_rotations()
    check_forests(2, (0, 3, 3, 1))
    check_forests(3, (0, 2, 1, 1, 2, 0))
    check_forests(4, (3, 0, 2, 1, 2, 3, 3, 0))
