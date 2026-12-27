"""Bound the finite-box remainder using normalized exact moment envelopes."""
if not __debug__:
    raise SystemExit('run without optimisation')
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
from math import comb,factorial,isqrt,prod
from pathlib import Path
import json
from legacy import powers

K=14
raw=Path('axis-grid-2.json').read_bytes()
assert raw.endswith(b'\n')
assert sha256(raw[:-1]).hexdigest()=='e86f02bb51d1a432fcb92d1776cd6e24cf1c6255e7772dc1ef24ed6922e92483'
delta=json.loads(raw)
assert len(delta)==50 and all(x<0 for x in delta)

def add(a,b):
    p=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):p[i]+=x
    for i,x in enumerate(b):p[i]+=x
    return p

def mul(a,b):
    p=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return p

def scale(a,r):return [r*x for x in a]

def value(poly,t):return sum(c*t**i for i,c in enumerate(poly))

C=[Counter() for _ in range(K+1)]
for line in Path('types.txt').read_text().splitlines():
    k,r,x=map(int,line.split())
    assert 0<=r<=k<=K and x>0 and r not in C[k]
    C[k][r]=x
A=[]
for k in range(K+1):
    p=[Q(0)]
    for r,n in C[k].items():
        b=[Q(0)]*(k-r)+[Q(n,factorial(r)*factorial(k)**2)]
        for j in range(1,r):b=mul(b,[Q(1),Q(-j)])
        p=add(p,b)
    A.append(p)
S=[[Q(0)]]
for k in range(1,K+1):
    p=scale(A[k],(-1)**(k-1)*k)
    for j in range(1,k):p=add(p,scale(mul(A[j],S[k-j]),(-1)**(j-1)))
    assert len(p)<=k
    S.append(p)
for a in (5,6,7,13,51,512):
    coeff=[Q(sum(n*comb(a,r) for r,n in C[k].items()),a**k*factorial(k)**2) for k in range(K+1)]
    assert coeff==[value(p,Q(1,a)) for p in A]
    assert powers(coeff)==[value(p,Q(1,a)) for p in S]

def bernstein_bounds(p,lo,hi):
    d=len(p)-1
    power=[sum(p[j]*comb(j,k)*lo**(j-k) for j in range(k,d+1))*(hi-lo)**k for k in range(d+1)]
    values=[sum(power[k]*Q(comb(i,k),comb(d,k)) for k in range(i+1)) for i in range(d+1)]
    assert values[0]==value(p,lo) and values[-1]==value(p,hi)
    return min(values),max(values)

splits=16
M=[max(abs(x) for i in range(splits) for x in bernstein_bounds(p,Q(i,5*splits),Q(i+1,5*splits))) for p in S]
assert M[1]==1 and all(x>0 for x in M[1:])
E=[Q(C[k][k],factorial(k)**3) for k in range(K+1)]
assert E[1]==1 and E[2]==Q(3,8)
D=[comb(k,2)*E[k] for k in range(K+1)]
U=[comb(k,2)**2*E[k] for k in range(K+1)]
L=[Q(0) if k<2 else Q(k,2)*m for k,m in enumerate(M)]
R=[Q(0)]
for k in range(1,K+1):
    R.append(k*U[k]+sum(E[j]*R[k-j]+U[j]*M[k-j]+D[j]*L[k-j] for j in range(1,k)))
cap=Q(1,10**6)
error=Q(0)
groups=Counter(tuple(sorted(2+i+j for i,j in enumerate(p))) for p in permutations(range(7)))
for row,n in groups.items():
    constant=prod(M[t] for t in row)
    linear=sum(L[m]*prod(M[t] for j,t in enumerate(row) if i!=j) for i,m in enumerate(row))
    rem=(prod(M[t]+cap*L[t]+cap**2*R[t] for t in row)-constant-cap*linear)/cap**2
    assert rem>=0
    error+=n*rem

scale_det=factorial(14)**21
cut=512
margin=min(-Q(delta[-1],scale_det)*Q(comb(cut-5,49),cut**49),
    min(-Q(sum(x*comb(a-5,i) for i,x in enumerate(delta)),scale_det*a**49) for a in range(5,cut)))
assert margin>0 and error>0
q=4*error/margin
bound=max(2000000,isqrt(q.numerator//q.denominator)+1)
assert Q(2,bound)<=cap and error*Q(2,bound)**2<margin
assert Q(2,bound-1)>cap or error*Q(2,bound-1)**2>=margin
assert bound<815403559865049694258950903656944830763044
print(json.dumps({'fixedSideAtLeast':5,'minimumEachGrowingSide':bound,'strictSign':-1,
    'shift':2,'order':7,'BernsteinIntervals':splits,'guardCap':str(cap),'uniformMargin':str(margin),
    'uniformQuadraticError':str(error),'anchorControls':6,'predecessorRejected':True},sort_keys=True))
