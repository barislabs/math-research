"""Count compressed antichains and compute exact moments and determinants."""
from collections import Counter
from itertools import combinations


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
