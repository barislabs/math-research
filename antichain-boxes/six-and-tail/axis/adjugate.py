"""Exact diagonal-scaled inverse norm bound for the uniform box tail."""
if not __debug__:
    raise SystemExit('run without optimisation')
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm,isqrt
from hashlib import sha256
from pathlib import Path
import json
from legacy import determinant
from sharpen import S as moments, R, M, margin, bound as previous, bernstein_bounds, value, add, mul, scale

N=7
pairs=list(combinations_with_replacement(range(N),2))

def cofactor_values(t):
    a=[value(m,t) for m in moments]
    q=lcm(*(x.denominator for x in a))
    a=[int(x*q) for x in a]
    vals={}
    for i,j in pairs:
        sub=[[a[r+c+2] for c in range(N) if c!=j] for r in range(N) if r!=i]
        vals[i,j]=Q((-1)**(i+j)*determinant(sub),q**(N-1))
    return vals

step=256
samples=[cofactor_values(Q(k,step)) for k in range(49)]
extra=[(t,cofactor_values(t)) for t in (Q(1,5),Q(1,7),Q(1,512))]

def coefficients(seq):
    p=[Q(0)]; basis=[Q(1)]; k=0
    while seq:
        p=add(p,scale(basis,seq[0]))
        seq=[b-a for a,b in zip(seq,seq[1:])]
        k+=1
        basis=mul(basis,[Q(1-k,k),Q(step,k)])
    return p

poly={}
for i,j in pairs:
    # The minor has six factors of degree at most row+column+1.
    degree=48-i-j
    p=coefficients([sample[i,j] for sample in samples[:degree+1]])
    for n in range(degree+1,49):assert value(p,Q(n,step))==samples[n][i,j]
    for t,row in extra:assert value(p,t)==row[i,j]
    poly[i,j]=p

def pol(i,j):return poly[min(i,j),max(i,j)]

# A single common norm across the full parameter interval.
intervals=32
C=[[max(abs(b) for l in range(intervals) for b in bernstein_bounds(pol(i,j),Q(l,5*intervals),Q(l+1,5*intervals)))
     for j in range(N)]for i in range(N)]
P=[[R[i+j+2]+Q((i+1)*(j+1),4)*M[i+j+2] for j in range(N)] for i in range(N)]
Z=[[sum(C[i][k]*P[k][j] for k in range(N)) for j in range(N)] for i in range(N)]


def norm(weights):
    return max(sum(x*w for x,w in zip(row,weights,strict=True))/weights[i] for i,row in enumerate(Z))


def threshold(k):
    assert k>0
    x=4*k/margin
    ans=isqrt(x.numerator//x.denominator)+1
    assert k*Q(2,ans)**2<margin and k*Q(2,ans-1)**2>=margin
    return ans

unweighted=norm([1]*N)
weight=[1]*N
for _ in range(16):
    proposed=[sum(x*w for x,w in zip(row,weight,strict=True)) for row in Z]
    scale_by=min(proposed)
    assert scale_by>0
    weight=[max(1,int(Q(10**6)*x/scale_by)) for x in proposed]
weighted=norm(weight)
assert weighted<=unweighted
answer=threshold(weighted)
assert answer == 3145975089910 and answer < previous
result={'previousThreshold':previous,'unweightedThreshold':threshold(unweighted),'weightedThreshold':answer,
 'weights':weight,'norm':str(weighted),'margin':str(margin),'intervals':intervals,'cofactorDegrees':[48-i-j for i,j in pairs],
 'independentInterpolationControls':len(extra),'predecessorRejected':True}
Path('cofactor-bounds.json').write_text(json.dumps({'C':[[str(v) for v in row] for row in C],
     'P':[[str(v) for v in row] for row in P],'weighted':result},sort_keys=True)+'\n')
print(json.dumps(result,sort_keys=True))
