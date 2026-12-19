"""Independent direct checks for the unrestricted triple argument."""

from itertools import combinations_with_replacement
from independent import binary_product, one_peak


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    checked = 0
    for gaps in combinations_with_replacement(range(3, 65), 3):
        p = binary_product(gaps)
        assert one_peak(p), gaps
        A, B, C = [g+1 for g in gaps]
        d = [x-y for x, y in zip(p, [0]+p)]
        assert min(d[:B]) > 0 and max(d[A+B:] or [0]) <= 0
        assert all(d[i] <= d[i-1]+int(A == B == i-3) for i in range(B, A+B))
        checked += 1
    print(checked, 'triples checked')
