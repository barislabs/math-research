from collections import Counter
from itertools import combinations
from math import comb, factorial
import json
from hashlib import sha256

if not __debug__:
    raise SystemExit("Assertions must be enabled. Run python -B check.py.")


def counts(degrees):
    states={(1,1,1,1,-1,0,0):1}
    answer=[Counter({(0,0):1})]
    for k in range(1,degrees+1):
        next_states=Counter()
        for state,multiplicity in states.items():
            q=state[:4]
            last,u,v=state[4:]
            for c in range(4):
                uses=(u+1,u) if u and c>last else (u+1,)
                for r in range(1,min(q[c]-1,v)+1):
                    z=q[:c]+tuple(min(r,a) for a in q[c:])
                    for rows in uses:
                        next_states[(*z,c,rows,v)]+=multiplicity
                for r in range(1,q[c]+1):
                    z=tuple(a+(a>=r) for a in q[:c])+tuple(min(r,a) for a in q[c:])
                    for rows in uses:
                        next_states[(*z,c,rows,v+1)]+=multiplicity
        states=next_states
        out=Counter()
        for s,multiplicity in states.items():
            out[s[5],s[6]]+=multiplicity
        assert all(out[u,v]==out[v,u] for u,v in out)
        answer.append(out)
    return answer


def ideal_polynomial(b,n):
    heights=[tuple(r[b-1-i]-(b-1-i) for i in range(b)) for r in combinations(range(b+n),b)]
    zero=(0,)*b
    def maxima(row,new):
        return sum(x>y and (i+1==b or x>row[i+1])
                   for i,(x,y) in enumerate(zip(row,new)))
    hist={r:Counter({0:1}) for r in heights}
    for _ in range(3):
        next_hist={r:Counter() for r in heights}
        for a,cs in hist.items():
            for b0 in heights:
                if any(x<y for x,y in zip(a,b0)):continue
                bump=maxima(a,b0)
                for k,c in cs.items():next_hist[b0][k+bump]+=c
        hist=next_hist
    out=Counter()
    for a,cs in hist.items():
        bump=maxima(a,zero)
        for k,c in cs.items():out[k+bump]+=c
    return out


def coeff(types,b,n):
    return [sum(c*comb(b,u)*comb(n,v) for (u,v),c in row.items()) for row in types]


def powers(cs):
    s=[0]
    for k in range(1,len(cs)):
        s.append((-1)**(k-1)*k*cs[k] + sum((-1)**(j-1)*cs[j]*s[k-j] for j in range(1,k)))
    return s


def bareiss(M):
    a=[row[:] for row in M]
    sign=denom=1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:return 0
        if j!=i:
            sign=-sign
            a[i],a[j]=a[j],a[i]
        p=a[i][i]
        for r in range(i+1,len(a)):
            for c in range(i+1,len(a)):
                a[r][c], rem = divmod(p*a[r][c]-a[r][i]*a[i][c],denom)
                assert rem==0
        denom=p
    return sign*a[-1][-1]


def differences(row):
    out=[]
    while row:
        out.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    return out

def main():
    types = counts(14)
    small = [(1, 3), (2, 3), (3, 3), (3, 4), (4, 4)]
    for b, n in small:
        actual = coeff(types, b, n)
        ideals = ideal_polynomial(b, n)
        assert actual == [ideals[k] for k in range(15)], (b, n)
        assert not any(k >= 15 and c for k, c in ideals.items()), (b, n)

    bound, degree, order, shift = 4, 49, 7, 2
    scale = factorial(14)**2
    matrix = [[0]*(degree+1) for _ in range(degree+1)]
    for i in range(degree+1):
        b = bound+i
        for j in range(i, degree+1):
            n = bound+j
            sums = powers(coeff(types, b, n))
            scaled = [divmod(s*scale, b*n) for s in sums]
            assert all(r == 0 for _, r in scaled)
            matrix[i][j] = matrix[j][i] = bareiss([
                [scaled[shift+k+l][0] for l in range(order)]
                for k in range(order)
            ])
    across = [differences(row) for row in matrix]
    table = [list(row) for row in zip(*(differences(list(col)) for col in zip(*across)))]
    assert table == [list(row) for row in zip(*table)]
    assert table[0][0] < 0
    assert all(c <= 0 for row in table for c in row)
    digest = sha256(json.dumps(table, separators=(',', ':')).encode()).hexdigest()
    assert digest == 'a1f2b8067bcbebce29db3668d65398bd294d5ecd6de1d0e9e20fc663ada4d384'
    print(json.dumps(dict(bound=bound, degree=degree, order=order, shift=shift,
                          small_ideal_checks=len(small), forward_coefficients=len(table)**2,
                          positive_coefficients=0, coefficients_sha256=digest), sort_keys=True))


if __name__ == '__main__':
    main()
