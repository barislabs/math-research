"""Check the exact antichain root classification for the 3 by 4 boxes."""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial, gcd, lcm, prod

if not __debug__:
    raise SystemExit("Assertions must be enabled. Run python -B check.py.")


def height_groups(a, b):
    """Count surjections onto ordered occupied heights using full level sets."""
    sites = [(i, j) for i in range(a) for j in range(b)]
    size = len(sites)
    lowers = [sum(1 << i for i, (x, y) in enumerate(sites)
                  if (x, y) != (u, v) and x <= u and y <= v) for u, v in sites]
    dp = [[1] + [0] * size]
    tally = [[0] * (size + 1) for _ in range(size + 1)]
    tally[0][0] = 1
    for mask in range(1, 1 << size):
        top = sum(1 << k for k, below in enumerate(lowers)
                  if mask & (1 << k) and not mask & below)
        levels = [0] * (size + 1)
        subset = top
        while subset:
            for k, count in enumerate(dp[mask ^ subset][:-1]):
                levels[k + 1] += count
            subset = (subset - 1) & top
        dp.append(levels)
        for h, count in enumerate(levels):
            tally[mask.bit_count()][h] += count
    return tally


def direct(a, b, n):
    """Enumerate compatible projected sites and heights directly."""
    sites = [(i, j) for i in range(a) for j in range(b)]
    earlier = [[j for j, (x, y) in enumerate(sites[:i]) if x <= u and y <= v]
               for i, (u, v) in enumerate(sites)]
    counts = [0] * (len(sites) + 1)

    def visit(i, assignment, k):
        if i == len(sites):
            counts[k] += 1
            return
        visit(i + 1, (*assignment, n + 1), k)
        for h in range(1, min((assignment[j] for j in earlier[i]), default=n+1)):
            visit(i + 1, (*assignment, h), k + 1)

    visit(0, (), 0)
    return counts


def witness(poly):
    poly = primitive(poly)
    chain = [poly, primitive([i * x for i, x in enumerate(poly) if i])]
    while out := remainder(*chain[-2:]):
        chain.append(out)
    last = [p[-1] for p in chain]
    constant = [p[0] for p in chain]
    degrees = [len(p) - 1 for p in chain]
    sign = lambda x: (x > 0) - (x < 0)
    signs = [[sign(c) for c in values] for values in (
        [(-1)**d * a for d, a in zip(degrees, last)], constant, last)]
    variation = [sign_changes(s) for s in signs]
    return dict(coefficients=poly, chain=chain, signs=signs, variation=variation,
                negative=variation[0] - variation[1], positive=variation[1] - variation[2],
                gcd_degree=degrees[-1])


def extension_totals(a,b):
    sites=[(i,j) for i in range(a) for j in range(b)]
    d=len(sites)
    previous=[sum(1<<i for i,(u,v) in enumerate(sites) if (u,v)!=(x,y) and u<=x and v<=y)
              for x,y in sites]
    totals=[0]*(d+1)
    memo=[0]*(1<<d)
    memo[0]=1
    totals[0]=1
    direct_count=0
    for mask in range(1,1<<d):
        bits=mask
        nodes=[]
        while bits:
            bit=bits&-bits
            i=bit.bit_length()-1
            if not previous[i]&mask:
                memo[mask]+=memo[mask^bit]
            nodes.append(i)
            bits^=bit
        totals[len(nodes)]+=memo[mask]
        if len(nodes)<=4:
            count=0
            for order in permutations(nodes):
                remaining=mask
                for i in order:
                    if previous[i]&remaining:
                        break
                    remaining^=1<<i
                count+=not remaining
            assert count==memo[mask], (a,b,mask)
            direct_count+=1
    hooks=prod(a+b-i-j-1 for i,j in sites)
    assert memo[-1]*hooks==factorial(d)
    return totals,direct_count


def primitive(poly):
    while poly and poly[-1]==0:
        poly.pop()
    if not poly:
        return []
    den=lcm(*(Fraction(x).denominator for x in poly))
    integers=[int(x*den) for x in poly]
    divisor=gcd(*integers)
    return [x//divisor for x in integers]


def remainder(a,b):
    values=list(map(Fraction,a))
    while len(values)>=len(b):
        index=len(values)-len(b)
        q=values[-1]/b[-1]
        for i,v in enumerate(b):
            values[index+i]-=q*v
        while values and values[-1]==0:
            values.pop()
    return primitive([-v for v in values])


def sign_changes(seq):
    seq=[v>0 for v in seq if v]
    return sum(a!=b for a,b in zip(seq,seq[1:]))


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


DEGREE = 132
OFFSET = 7
levels = height_groups(3, 4)
extensions, brute_subsets = extension_totals(3, 4)
assert [row[k] for k, row in enumerate(levels)] == extensions


def polynomial(n):
    return [sum(a*comb(n,j) for j,a in enumerate(row)) for row in levels]


def power_sums(coeff):
    size=len(coeff)-1
    assert coeff[0]==1
    sums=[size]
    for k in range(1,2*size-1):
        a=sum(coeff[j]*sums[k-j] for j in range(1,min(size,k-1)+1))
        if k<=size:
            a+=k*coeff[k]
        sums.append(-a)
    return sums


def matrix(coeff):
    p=power_sums(coeff)
    return [[p[i+j] for j in range(len(coeff)-1)] for i in range(len(coeff)-1)]


def bareiss(matrix):
    a=[list(r) for r in matrix]
    n=len(a)
    prior=1
    sign=1
    for k in range(n-1):
        if a[k][k]==0:
            i=next((i for i in range(k+1,n) if a[i][k]),None)
            if i is None:
                return 0
            a[i],a[k]=a[k],a[i]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j],remainder=divmod(a[i][j]*pivot-a[i][k]*a[k][j],prior)
                assert not remainder
            a[i][k]=0
        prior=pivot
    return sign*a[-1][-1]


def determinant_fraction(matrix):
    a=[list(map(Fraction,r)) for r in matrix]
    d=Fraction(1)
    for k in range(len(a)):
        i=next((i for i in range(k,len(a)) if a[i][k]),None)
        if i is None:
            return 0
        if i!=k:
            a[i],a[k]=a[k],a[i]
            d=-d
        pivot=a[k][k]
        d*=pivot
        for i in range(k+1,len(a)):
            factor=a[i][k]/pivot
            for j in range(k+1,len(a)):
                a[i][j]-=factor*a[k][j]
    return d


def integer_power(newton):
    """Return ordinary coefficients multiplied by 132!, centered at t=7."""
    common=factorial(DEGREE)
    result=[0]*(DEGREE+1)
    falling=[1]
    for k,value in enumerate(newton):
        weighted=value*(common//factorial(k))
        for j,v in enumerate(falling):
            result[j]+=weighted*v
        if k==DEGREE:
            break
        next=[0]*(k+2)
        for j,v in enumerate(falling):
            next[j]-=k*v
            next[j+1]+=v
        falling=next
    return result


def eval_scaled(coeff,x):
    z=0
    for a in reversed(coeff):
        z=z*x+a
    y,m=divmod(z,factorial(DEGREE))
    assert not m
    return y


def checked_sturm(n):
    coeff=polynomial(n)
    while coeff[-1]==0:
        coeff.pop()
    if n<=3:
        assert coeff+[0]*(13-len(coeff))==direct(3,4,n)
    sturm=witness(coeff)
    H=hermite_inertia(coeff)
    assert H[2]==0 and H[0]-H[1]==sturm['negative']+sturm['positive']
    assert sturm['positive']==0 and sturm['gcd_degree']==0
    return {'n':n,'degree':len(coeff)-1,'real':sturm['negative'],'pairs':H[1],'variation':sturm['variation'],
            'hermite':H,'certificate':sturm}



def main():
    small = [checked_sturm(n) for n in range(1, 7)]
    assert [(r['degree'], r['real'], r['pairs']) for r in small] == [
        (3, 3, 0), (6, 6, 0), (8, 6, 1), (10, 4, 3), (11, 5, 3), (12, 8, 2)]
    values = [-bareiss(matrix(polynomial(n))) for n in range(OFFSET, OFFSET + DEGREE + 1)]
    forward = []
    row = values[:]
    while row:
        forward.append(row[0])
        row = [b - a for a, b in zip(row, row[1:])]
    ordinary = integer_power(forward)
    assert len(ordinary) == 133 and all(c > 0 for c in ordinary)
    assert [eval_scaled(ordinary, i) for i in range(DEGREE + 1)] == values
    for n in (7, 13, 37, 139, 141, 400):
        H = matrix(polynomial(n))
        assert -determinant_fraction(H) == -bareiss(H) == eval_scaled(ordinary, n - OFFSET) > 0
    at_seven = checked_sturm(7)
    assert at_seven['hermite'] == (9, 3, 0) and at_seven['real'] == 6
    assert at_seven['variation'] == [9, 3, 3]
    print(f"Compressed levels checked against linear extensions and {brute_subsets} brute-force subsets.")
    print("Small heights n=1 through 6: nonreal conjugate pairs 0, 0, 1, 3, 3, 2. All roots simple.")
    print("All 133 ordinary coefficients of -D(7+x) are positive. Six independent determinant checks passed.")
    print("For every integer n >= 7: six simple negative roots and three simple nonreal conjugate pairs.")


if __name__ == "__main__":
    main()
