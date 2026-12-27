"""Exact bivariate Newton sign check for fixed side seven."""
from hashlib import sha256
import json
from itertools import product
from math import comb, factorial
from pathlib import Path
from legacy import compress, determinant, distinct, ideals, powers

if not __debug__:
    raise SystemExit('run without optimisation')

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def differences(row):
    result=[]
    while row:
        result.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    return result

M=13
from collections import Counter
import subprocess
small=compress(7,6)
types=[Counter() for _ in range(M+1)]
for line in Path('rank-counts-13.txt').read_text().splitlines():
    k,u,v,num=map(int,line.split())
    require(0<=u<=k<=M and 0<=v<=k and num>0 and (u,v) not in types[k],'bad compressed rank binding')
    types[k][u,v]=num
require(types[:7]==small,'packed counting recurrence differs on small inputs')
require([r[k,k] for k,r in enumerate(types)]==distinct(7,M),'distinct rank mismatch')
for k in range(1,M+1):
    require(2*types[k][k-1,k]==k*types[k][k,k]-7*k*types[k-1][k-1,k-1],
            'one-tie rank mismatch')
a=7
def coeff(b,c):
    ub=[comb(b,k) for k in range(M+1)]
    vc=[comb(c,k) for k in range(M+1)]
    return [sum(n*ub[u]*vc[v] for (u,v),n in rec.items()) for rec in types]
small=[]
for b,heights in [(3,[3,6]),(4,[4,6]),(5,[5,6]),(7,[7])]:
    for c,values in ideals(a,b,heights,M):
        require(values==coeff(b,c),f'ideal mismatch {b,c}')
        small.append((b,c))
require(len(small)==7,'missing independent checks')
OUT=[]
for order,shift in [(7,1)]:
    degree=order*(shift+order-2)
    require(degree in (42,49),'unexpected determinant degree')
    scale=factorial(shift+2*(order-1))**2
    table=[[0]*(degree+1) for _ in range(degree+1)]
    for i in range(degree+1):
        for j in range(i,degree+1):
            b,c=7+i,7+j
            exact=powers(coeff(b,c))
            moments=[]
            for moment in exact:
                x,r=divmod(moment*scale,b*c)
                require(r==0,'nonintegral scaled moment')
                moments.append(x)
            h=determinant([[moments[shift+k+l] for l in range(order)] for k in range(order)])
            table[i][j]=table[j][i]=h
    rows=[differences(r) for r in table]
    mixed=[list(r) for r in zip(*(differences(list(c)) for c in zip(*rows)))]
    require(mixed==list(map(list,zip(*mixed))),'asymmetric Newton table')
    positive=[(i,j) for i,j in product(range(degree+1),repeat=2) if mixed[i][j]>0]
    negative=sum(x<0 for r in mixed for x in r)
    digest=sha256(json.dumps(mixed,separators=(',',':')).encode()).hexdigest()
    filename=Path(f'newton-shift-{shift}.json')
    with filename.open('x') as out:json.dump(mixed,out,separators=(',',':'))
    require(negative==(degree+1)**2, 'nonnegative Newton coefficient')
    summary={'order':order,'shift':shift,'degree':degree,'constantSign':(mixed[0][0]>0)-(mixed[0][0]<0),
             'negative':negative,'positive':len(positive),'positiveExamples':positive[:24],
             'zero':(degree+1)**2-len(positive)-negative,'sha256':digest,'small':small,
             'allPositive':len(positive)==(degree+1)**2}
    OUT.append(summary)
    print(json.dumps(summary,sort_keys=True),flush=True)
