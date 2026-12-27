from hashlib import sha256
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
import json
import sys

if not __debug__:
    raise SystemExit('Run the checker with assertions enabled.')

def count_types(degree):
    states = {(1, 1, 1, -1, 0, 0): 1}
    totals = [Counter({(0, 0): 1})]
    for _ in range(degree):
        following = Counter()
        for (*minima, last, rows, ranks), count in states.items():
            for colour in range(3):
                new_rows = ((rows + 1, rows) if colour > last and rows else (rows + 1,))
                threshold = minima[colour]
                for rank in range(1, min(threshold - 1, ranks) + 1):
                    updated = tuple(x if i < colour else min(rank, x)
                                    for i, x in enumerate(minima))
                    for u in new_rows:
                        following[(*updated, colour, u, ranks)] += count
                for rank in range(1, threshold + 1):
                    lifted = tuple(x + (x >= rank) for x in minima)
                    updated = tuple(x if i < colour else min(rank, x)
                                    for i, x in enumerate(lifted))
                    for u in new_rows:
                        following[(*updated, colour, u, ranks + 1)] += count
        states = following
        combined = Counter()
        for (*_, u, v), count in states.items():
            combined[u, v] += count
        assert all(combined[u, v] == combined[v, u] for u, v in combined)
        totals.append(combined)
    return totals


def compressed(b, n):
    heights = [tuple(r[b-1-j]-(b-1-j) for j in range(b))
               for r in combinations(range(n+b), b)]
    counts = Counter()
    for rows in product(heights, repeat=3):
        if any(rows[i][j] < rows[i+1][j] for i in range(2) for j in range(b)):
            continue
        maxima = sum(bool(h and (j+1 == b or h > row[j+1]) and
                          (i == 2 or h > rows[i+1][j]))
                     for i, row in enumerate(rows) for j, h in enumerate(row))
        counts[maxima] += 1
    return counts


def determinant(rows):
    M=[row[:] for row in rows]
    n=len(M)
    old=sign=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if M[i][k]),None)
        if pivot is None:
            return 0
        if pivot!=k:
            M[k],M[pivot]=M[pivot],M[k]
            sign=-sign
        a=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j],rem=divmod(a*M[i][j]-M[i][k]*M[k][j],old)
                assert rem==0
        old=a
    return sign*M[-1][-1]

def exact_entry(b,n,cb,cn,types):
    coeff=[sum(c*cb[u]*cn[v] for (u,v),c in r.items()) for r in types]
    s=[0]
    for k in range(1,15):
        s.append((-1)**(k-1)*k*coeff[k]+
                 sum((-1)**(j-1)*coeff[j]*s[k-j] for j in range(1,k)))
    factor=factorial(14)**2
    assert all((factor*a)%(b*n)==0 for a in s[1:])
    return determinant([[(factor*s[i+j+2])//(b*n) for j in range(7)] for i in range(7)])

def delta(row):
    output=[]
    while row:
        output.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    return output

def differences(start,types):
    indices=range(start,start+50)
    binom={i:[comb(i,j) for j in range(15)] for i in indices}
    M=[[0]*50 for _ in indices]
    for i,b in enumerate(indices):
        for j in range(i,50):
            n=start+j
            M[i][j]=M[j][i]=exact_entry(b,n,binom[b],binom[n],types)
    across=[delta(row) for row in M]
    d=list(map(list,zip(*(delta(list(col)) for col in zip(*across)))))
    assert d==list(map(list,zip(*d)))
    return d

def main():
    starts=[int(x) for x in sys.argv[1:]] or [DEFAULT_BOUND]
    assert all(x>=1 for x in starts)
    types=count_types(14)
    assert [t[k,k] for k,t in enumerate(types)][:9]==[1,3,12,56,289,1603,9391,57437,363773]
    for b,n in [(1,1),(1,3),(2,2),(2,4),(3,3),(3,4),(4,3),(4,4)]:
        exact=Counter({k:sum(c*comb(b,u)*comb(n,v) for (u,v),c in row.items())
                       for k,row in enumerate(types)})
        assert exact==compressed(b,n)
    for start in starts:
        d=differences(start,types)
        positives=[(i,j) for i,r in enumerate(d) for j,c in enumerate(r) if c>0]
        result={'B':start,'constant':str(d[0][0]),'positives':len(positives),
                'first_positives':positives[:8],
                'coefficients_sha256':sha256(json.dumps(d,separators=(',',':')).encode()).hexdigest()}
        print(json.dumps(result),flush=True)
        if not positives and d[0][0]<0:
            return 0
    return 1

DEFAULT_BOUND=4
if __name__=='__main__':
    raise SystemExit(main())
