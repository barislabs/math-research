"""Count box antichains and certify tested roots in exact rational arithmetic."""

import argparse
from fractions import Fraction
from functools import cache
from math import comb, prod

BASE = [(i, j) for i in range(3) for j in range(3)]
PREDECESSORS = [
    sum(1 << a for a, (x, y) in enumerate(BASE) if (x, y) != (i, j) and x <= i and y <= j)
    for i, j in BASE
]


@cache
def height_classes(mask):
    if not mask:
        return (1,)
    minimal = sum(1 << i for i in range(9) if mask >> i & 1 and not mask & PREDECESSORS[i])
    result = [0] * (mask.bit_count() + 1)
    level = minimal
    while level:
        for k, count in enumerate(height_classes(mask ^ level)):
            result[k+1] += count
        level = (level-1) & minimal
    return tuple(result)


def count_table():
    rows = [[0]*10 for _ in range(10)]
    for mask in range(1 << 9):
        for k, count in enumerate(height_classes(mask)):
            rows[mask.bit_count()][k] += count
    return rows


def binomial_coefficients(rows, n):
    return [sum(count*comb(n,k) for k,count in enumerate(row)) for row in rows]


def direct(n):
    """Deletion recurrence on the comparability graph of the full box."""
    points = [(x,y,z) for x,y in BASE for z in range(n)]
    compare = [sum(1 << j for j,(a,b,c) in enumerate(points)
                   if (x<=a and y<=b and z<=c) or (a<=x and b<=y and c<=z))
               for x,y,z in points]

    @cache
    def recurse(mask):
        if not mask:
            return (1,)
        i = max((j for j in range(len(points)) if mask>>j & 1),
                key=lambda j:(mask & compare[j]).bit_count())
        without = recurse(mask ^ (1 << i))
        with_i = (0,)+recurse(mask & ~compare[i])
        return tuple((without[k] if k<len(without) else 0)+(with_i[k] if k<len(with_i) else 0)
                     for k in range(max(len(without),len(with_i))))

    return recurse((1 << len(points))-1)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def division(a,b):
    a = list(map(Fraction,a))
    b = list(map(Fraction,b))
    q = [Fraction(0)]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        j = len(a)-len(b)
        q[j] = a[-1]/b[-1]
        for i,c in enumerate(b):
            a[j+i] -= q[j]*c
        trim(a)
    return trim(q),a


def derivative(a):
    return [k*c for k,c in enumerate(a) if k]


def gcd(a,b):
    while b:
        a,b = b,division(a,b)[1]
    return [Fraction(v)/a[-1] for v in a]


def sign(value):
    return (value>0)-(value<0)


def variation(values):
    signs = [sign(v) for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def root_counts(a):
    repeated = gcd(a,derivative(a))
    squarefree = division(a,repeated)[0]
    chain = [squarefree, derivative(squarefree)]
    while True:
        remainder = division(*chain[-2:])[1]
        if not remainder:
            break
        chain.append([-v/abs(remainder[-1]) for v in remainder])
    minus = variation([p[-1]*(-1)**(len(p)-1) for p in chain])
    plus = variation([p[-1] for p in chain])
    at_zero = variation([p[0] for p in chain])
    return minus-at_zero, at_zero-plus, len(repeated)-1


def choose(n, k):
    return comb(n,k) if 0 <= k <= n else 0


def weights(k):
    """The five shifted-binomial weights in Witek's A338217 formula."""
    return (choose(9,k),
            10*choose(7,k-2)-choose(6,k-2),
            20*choose(5,k-4)+choose(3,k-3)-choose(3,k-5),
            10*choose(3,k-6)+choose(2,k-5)+choose(3,k-5),
            choose(2,k-7))


def witek(n):
    return [sum(weight*choose(n+i,k) for i,weight in enumerate(weights(k))) for k in range(10)]


def vandermonde_table():
    return [[sum(weight*choose(i,k-r) for i,weight in enumerate(weights(k)))
             for r in range(10)] for k in range(10)]


def inertia(matrix):
    """Exact symmetric congruence elimination; return positive, negative, zero counts."""
    positive = negative = 0
    while matrix:
        length = len(matrix)
        pivot = next((i for i in range(length) if matrix[i][i]), None)
        if pivot is None:
            pair = next(((i,j) for i in range(length) for j in range(i) if matrix[i][j]), None)
            if pair is None:
                return positive, negative, length
            i,j = pair
            diag = matrix[i][i]+2*matrix[i][j]+matrix[j][j]
            for k in range(length):
                if k != i:
                    matrix[i][k] = matrix[k][i] = matrix[i][k]+matrix[j][k]
            matrix[i][i] = diag
            pivot = i
        value = matrix[pivot][pivot]
        positive += value>0
        negative += value<0
        rest = [i for i in range(length) if i!=pivot]
        matrix = [[matrix[i][j]-matrix[i][pivot]*matrix[pivot][j]/value
                   for j in rest] for i in rest]
    return positive, negative, 0


def hermite_inertia(poly):
    """Hermite trace matrix from Newton power sums."""
    degree = len(poly)-1
    if not degree:
        return 0,0,0
    monic = [Fraction(x,poly[-1]) for x in reversed(poly)]
    sums = [Fraction(degree)]
    for k in range(1,2*degree-1):
        total = sum(monic[i]*sums[k-i] for i in range(1,min(k-1,degree)+1))
        if k<=degree:
            total += k*monic[k]
        sums.append(-total)
    return inertia([[sums[i+j] for j in range(degree)] for i in range(degree)])


POINTS = [(0,0,1), (2,0,5), (1,0,1), (2,0,1), (20,21,7),
          (9,0,2), (67,300,10), (8,30,1), (11,60,1), (100,0,1)]


def signed_value(j, n):
    a,b,c = POINTS[j]
    return (-1)**j * sum(coef * (-(a*n+b))**k * (c*n*n)**(9-k)
                         for k,coef in enumerate(witek(n)))


def check_differences():
    assert len(POINTS) == 10 and POINTS[0] == (0, 0, 1)
    assert all(c > 0 for _, _, c in POINTS)
    for j,(a,b,c) in enumerate(POINTS):
        if j:
            p,q,r = POINTS[j-1]
            slope = a*r-p*c
            intercept = b*r-q*c
            assert slope>=0 and 6*slope+intercept>0, j
        row = [signed_value(j,n) for n in range(6,26)]
        first = []
        while row:
            first.append(row[0])
            row = [b-a for a,b in zip(row,row[1:])]
        assert len(first)==20 and min(first[:19])>0 and first[19]==0,(j,first)
        print('point',j,(a,b,c),'signed first differences orders 0..18:',*first[:19])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--small',action='store_true')
    mode.add_argument('--full',action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O or PYTHONOPTIMIZE')
    table = count_table()
    assert vandermonde_table()==table
    print('All 100 height-table entries agree by Vandermonde.')
    for n in range(1,6 if args.full else 4):
        assert tuple(trim(witek(n)))==direct(n), n
    print(f'Full-box deletion comparison passed for n=1..{5 if args.full else 3}.')
    for n in range(101 if args.full else 7):
        poly = trim(witek(n))
        assert poly==trim(binomial_coefficients(table,n))
        totals = prod(Fraction(n+i+j-1,i+j-1) for i in range(1,4) for j in range(1,4))
        assert sum(poly)==totals,n
        if n>=1:
            negative,positive,repeated = root_counts(poly)
            assert (negative,positive,repeated)==(len(poly)-1-2*int(3<=n<=5),0,0),n
    print(f'MacMahon totals and exact Sturm counts pass through n={100 if args.full else 6}.')
    for n,expected in ((1,(3,0,0)),(2,(5,0,0)),(3,(6,1,0)),(4,(7,1,0)),
                       (5,(8,1,0)),(6,(9,0,0))):
        p = trim(witek(n))
        observed = hermite_inertia(p)
        assert observed==expected and len(p)==sum(expected)+1,(n,observed)
        print('boundary n',n,'degree',len(p)-1,'Hermite inertia',observed)
    p5=trim(witek(5))
    assert p5[-1]==1 and p5[1]==45 and p5[8]==49
    assert sum(c*(-1)**k for k,c in enumerate(p5))==-20
    check_differences()
    print('Uniform certificate passed for all integers n>=6.')


if __name__=='__main__':
    main()
