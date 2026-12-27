"""Third-axis forward differences and a rational uniform two-axis tail."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
import json
from math import comb,factorial
from pathlib import Path
from legacy import distinct, determinant, powers

if not __debug__:
    raise SystemExit('run without optimisation')

K=14
types=[Counter() for _ in range(K+1)]
for line in Path('types.txt').read_text().splitlines():
    k,a,t=map(int,line.split())
    assert 0<=a<=k<=K and t>0 and a not in types[k]
    types[k][a]=t
assert len(types[0])==1
def count(a,k):
    return sum(t*comb(a,c) for c,t in types[k].items())
for a in range(1,7):
    stop=8 if a>=4 else 12
    assert [count(a,k) for k in range(stop+1)]==distinct(a,stop)
assert [types[k][k] for k in range(6)]==[1,1,3,17,151,1899]

def raw(a,shift):
    coeff=[Q(count(a,k),factorial(k)**2) for k in range(K+1)]
    s=powers(coeff)
    f=factorial(shift+12)**3
    v=[Q(s[j])*f/a for j in range(len(s))]
    matrix=[[int(v[shift+i+j]) for j in range(7)] for i in range(7)]
    assert all(v[shift+i+j]==matrix[i][j] for i in range(7) for j in range(7))
    return determinant(matrix)

def diffs(data):
    out=[]
    while data:
        out.append(data[0])
        data=[b-a for a,b in zip(data,data[1:])]
    return out

witnesses=[]
for shift in (1,2):
    degree=7*(shift+5)
    vals=[raw(a,shift) for a in range(5,5+degree+1)]
    coeff=diffs(vals)
    assert coeff[-1]<0 or coeff[-1]>0
    lookup=lambda a:sum(v*comb(a-5,i) for i,v in enumerate(coeff))
    for control in (5+degree+1,97,128):
        assert lookup(control)==raw(control,shift)
    largest=next((lo for lo in range(5,257)
                  if all(x<=0 for x in diffs([lookup(a) for a in range(lo,lo+degree+1)]))
                  and lookup(lo)<0),None)
    signs=[(x>0)-(x<0) for x in coeff]
    out={'shift':shift,'degree':degree,'coefficientSigns':Counter(signs),'signedStart':largest,
         'positiveFinite':[a for a in range(5,largest or 5) if lookup(a)>=0],
         'sha256':sha256(json.dumps(coeff,separators=(',',':')).encode()).hexdigest()}
    Path(f'axis-grid-{shift}.json').write_text(json.dumps(coeff,separators=(',',':'))+'\n')
    print(json.dumps(out,sort_keys=True),flush=True)
    witnesses.append((shift,degree,coeff,largest,lookup,out))
# Use one Hankel matrix for the whole integer half-line if possible.
selected=next((w for w in witnesses if w[3] is not None and not w[-1]['positiveFinite']),None)
if selected is None:raise SystemExit('no single all-a Newton anchor')
shift,degree,coeff,start,lookup,_=selected
# Scale s_k by a**(-k). Dividing raw moments by a first gives the
# displayed determinant normalization degree d=7(shift+5).
f=factorial(shift+12)**3
threshold=256
assert threshold>=max(2*(start+degree),start)
top=-Q(coeff[-1],f**7)*Q(comb(threshold-start,degree),threshold**degree)
finite=min(-Q(lookup(a),f**7*a**degree) for a in range(5,threshold))
margin=min(top,finite)
assert margin>0
E=[Q(1,factorial(k)) for k in range(K+1)]
eps=[E[k]*comb(k,2) for k in range(K+1)]
M=[Q(0)]
D=[Q(0)]
for k in range(1,K+1):
    M.append(k*E[k]+sum(E[j]*M[k-j] for j in range(1,k)))
    D.append(k*eps[k]+sum(E[j]*D[k-j]+eps[j]*M[k-j] for j in range(1,k)))
bound=Q(0)
from math import prod
for p in permutations(range(7)):
    terms=[shift+i+j for i,j in enumerate(p)]
    bound+=sum(D[m]*prod(M[t] for h,t in enumerate(terms) if h!=i) for i,m in enumerate(terms))
min_side=int(2*bound/margin)+1
assert bound*Q(2,min_side)<margin
print(json.dumps({'witnessShift':shift,'thirdAxisAllIntegerAFrom':5,'positiveMargin':str(margin),
    'rationalLipschitzBound':str(bound),'growingSidesAtLeast':min_side,'finiteCheckUntil':threshold-1},sort_keys=True))
