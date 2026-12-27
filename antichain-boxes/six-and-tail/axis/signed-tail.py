"""Use the exact shift-two linear term to bound the third-axis uniform tail."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
import json
from math import comb,factorial,isqrt,prod
from pathlib import Path
if not __debug__:
    raise SystemExit('run without optimisation')

K=14
shift=2
d=49
grid=Path('axis-grid-2.json')
raw=grid.read_bytes().strip()
assert sha256(raw).hexdigest()=='e86f02bb51d1a432fcb92d1776cd6e24cf1c6255e7772dc1ef24ed6922e92483'
delta=json.loads(raw)
assert len(delta)==d+1 and all(type(z) is int and z<0 for z in delta)
threshold=512
f=factorial(14)**3
def determinant(a):
    return Q(sum(x*comb(a-5,i) for i,x in enumerate(delta)),f**7*a**d)
leading=-Q(delta[-1],f**7)*Q(comb(threshold-5,d),threshold**d)
margin=min(leading,min(-determinant(a) for a in range(5,threshold)))
assert margin>0

# All three coordinates continuous gives a uniform coefficient upper bound.
ranks=[Counter() for _ in range(K+1)]
for line in Path('types.txt').read_text().splitlines():
    k,a,t=map(int,line.split())
    assert a not in ranks[k]
    ranks[k][a]=t
E=[Q(ranks[k][k],factorial(k)**3) for k in range(K+1)]
assert E[1]==1 and E[2]==Q(3,8)
C=[comb(k,2) for k in range(K+1)]
delta_E=[c*x for c,x in zip(C,E)]
remainder_E=[c*c*x for c,x in zip(C,E)]
M=[Q(0)]
linear=[Q(0)]
remainder=[Q(0)]
for k in range(1,K+1):
    M.append(k*E[k]+sum(E[j]*M[k-j] for j in range(1,k)))
    linear.append(Q(0) if k==1 else Q(k,2)*M[k])
    remainder.append(k*remainder_E[k]+sum(E[j]*remainder[k-j]+remainder_E[j]*M[k-j]+
                        delta_E[j]*linear[k-j] for j in range(1,k)))
error=Q(0)
for p in permutations(range(7)):
    terms=[shift+i+j for i,j in enumerate(p)]
    constant=prod(M[k] for k in terms)
    linear_abs=sum(linear[m]*prod(M[t] for h,t in enumerate(terms) if h!=i) for i,m in enumerate(terms))
    quadratic=prod(M[k]+linear[k]+remainder[k] for k in terms)-constant-linear_abs
    assert quadratic>=0
    error+=quadratic
assert error>0
q=4*error/margin
bound=isqrt(q.numerator//q.denominator)+1
assert bound>2 and error*Q(2,bound)**2<margin
assert error*Q(2,bound-1)**2>=margin
print(json.dumps({'firstSideEveryIntegerAtLeast':5,'growingSidesAtLeast':bound,
    'exactMargin':str(margin),'exactQuadraticErrorBound':str(error),
    'linearDeterminantCorrection':'28 times the negative anchor','shift':shift,
    'thirdAxisSignEntries':len(delta),'finiteAnchorCheckThrough':threshold-1}))
