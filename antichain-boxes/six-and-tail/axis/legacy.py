"""Exact finite and limiting tests for boxes with shortest side at least five."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
import json


def compress(colors, degree):
    states={(1,)*colors+(-1,0,0):1}
    answer=[Counter({(0,0):1})]
    for _ in range(degree):
        fresh=Counter()
        for state,n in states.items():
            q=state[:colors]
            last,u,v=state[colors:]
            for c in range(colors):
                rows=(u+1,u) if u and c>last else (u+1,)
                for rank in range(1,min(q[c]-1,v)+1):
                    minima=q[:c]+tuple(min(rank,x) for x in q[c:])
                    for j in rows:
                        fresh[(*minima,c,j,v)]+=n
                for rank in range(1,q[c]+1):
                    minima=tuple(x+(x>=rank) for x in q[:c])+tuple(min(rank,x) for x in q[c:])
                    for j in rows:
                        fresh[(*minima,c,j,v+1)]+=n
        states=fresh
        total=Counter()
        for s,n in states.items():total[s[-2:]]+=n
        assert all(total[u,v]==total[v,u] for u,v in total)
        answer.append(total)
    return answer


def ideals(a,b,levels,degree):
    rows=[tuple(r[a-1-i]-(a-1-i) for i in range(a)) for r in combinations(range(a+b),a)]
    zero=(0,)*a
    def bump(x,y):
        return sum(z>v and (i+1==a or z>x[i+1]) for i,(z,v) in enumerate(zip(x,y)))
    arcs=[]
    for x in rows:
        arcs.append([(j,bump(x,y)) for j,y in enumerate(rows) if all(z>=v for z,v in zip(x,y))])
    old=[[1]+[0]*degree for _ in rows]
    end=[bump(x,zero) for x in rows]
    targets=set(levels)
    for t in range(1,max(levels)+1):
        if t in targets:
            result=[0]*(degree+1)
            for d,cs in zip(end,old):
                for k in range(degree+1-d):result[k+d]+=cs[k]
            yield t,result
        if t==max(targets):break
        new=[[0]*(degree+1) for _ in rows]
        for i,edges in enumerate(arcs):
            for j,d in edges:
                for k in range(degree+1-d):new[j][k+d]+=old[i][k]
        old=new


def powers(cs):
    s=[0]
    for k in range(1,len(cs)):
        s.append((-1)**(k-1)*k*cs[k]+sum((-1)**(j-1)*cs[j]*s[k-j] for j in range(1,k)))
    return s


def determinant(a):
    a=[row[:] for row in a]
    sign=last=1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:return 0
        if j!=i:
            sign=-sign
            a[i],a[j]=a[j],a[i]
        d=a[i][i]
        for k in range(i+1,len(a)):
            for l in range(i+1,len(a)):
                a[k][l],rem=divmod(d*a[k][l]-a[k][i]*a[i][l],last)
                assert rem==0
        last=d
    return sign*a[-1][-1]


def signs(s):
    out={}
    for shift in (1,2):
        for order in range(2,(len(s)-shift+1)//2+1):
            v=determinant([[s[shift+i+j] for j in range(order)] for i in range(order)])
            out[f'{shift},{order}']=(v>0)-(v<0)
    return out


def distinct(colors,degree):
    states={(1,)*colors:1}
    total=[1]
    for _ in range(degree):
        fresh=Counter()
        for q,ways in states.items():
            for c in range(colors):
                for rank in range(1,q[c]+1):
                    nx=tuple(x+(x>=rank) for x in q[:c])+tuple(min(rank,x) for x in q[c:])
                    fresh[nx]+=ways
        states=fresh
        total.append(sum(states.values()))
    return total


def main():
    degree=8
    d=[distinct(a,degree) for a in range(degree+1)]
    c=[sum((-1)**(k-a)*comb(k,a)*d[a][k] for a in range(k+1)) for k in range(degree+1)]
    assert c[:5]==[1,1,3,17,151]
    v=powers([Fraction(x,factorial(k)**3) for k,x in enumerate(c)])
    factor=factorial(degree)**3
    assert all((x*factor).denominator==1 for x in v)
    print(json.dumps({'limitDegree':degree,'fullyDistinctCounts':c,
        'trivariateLimitSigns':signs([int(x*factor) for x in v])}),flush=True)
    small=compress(5,8)
    cases=0
    for a,b,levels in [(5,5,[5,6,7,10,16,24,40]),(5,6,[6,8,12]),(6,6,[6,7]),(5,8,[8])]:
        for n,row in ideals(a,b,levels,16):
            if a==5:
                compressed=[sum(count*comb(b,u)*comb(n,v) for (u,v),count in r.items()) for r in small]
                assert row[:9]==compressed,(a,b,n)
            result=signs(powers(row))
            print(json.dumps({'box':[a,b,n],'tiedSmallChecked':a==5,'coefficients':row,
              'HankelSigns':result,'witnesses':[k for k,v in result.items() if v<0]}),flush=True)
            cases+=1
    print(json.dumps({'testedBoxes':cases}))


if __name__=='__main__':
    main()
