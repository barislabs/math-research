"""Independent order-ideal coefficient controls."""
from itertools import combinations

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
