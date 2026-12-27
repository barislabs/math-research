from collections import Counter, deque
from itertools import combinations_with_replacement
import json
from pathlib import Path
import random

from check import covering, tree_from_edges

if not __debug__:
    raise SystemExit('Run the tests with assertions enabled.')


def chained(groups, N):
    edges=[]
    size=0
    p=None
    def point(parent):
        nonlocal size
        n=size
        size+=1
        if parent is not None:
            edges.append([parent,n])
        return n
    for _ in range(N):
        p=point(p)
    for arms in groups:
        p=point(p)
        for length in arms:
            q=p
            for _ in range(length):
                q=point(q)
    return size,edges


def audit(n, edges, witness):
    neighbors=[[] for _ in range(n)]
    for a,b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    covered=set()
    W=witness['W']
    for rad,centres in witness['centres'].items():
        assert len(centres)<=W
        for c in centres:
            queue=deque([(c,0)])
            seen={c}
            while queue:
                p,d=queue.popleft()
                covered.add(p)
                if d<rad:
                    for q in neighbors[p]:
                        if q not in seen:
                            seen.add(q)
                            queue.append((q,d+1))
    assert len(covered)==n


cases=[
    ('mixed-swap',6,*chained([(2,2)]*4+[(1,1,1)]*6,4)),
    ('mixed-no-pure',6,*chained([(1,1,1)]*6,24)),
    ('short-extended-shift',8,*chained([(3,3,3,3,1),(3,3,3,1),(3,3,3,1)]+[(3,3)]*4,0)),
    ('full-excess',6,*chained([(3,3)]*6,2)),
    ('short-individual',6,*chained([(1,1,1)]*5,2)),
]
want=['full-mixed-swapped','full-mixed-no-pure','short-shift','full-excess','short-individual']
summary=Counter()
for record,expected in zip(cases,want):
    name,W,n,edges=record
    ans=covering(tree_from_edges(n,edges),W)
    audit(n,edges,ans)
    assert ans['branch']==expected, (name,ans)
    if name=='short-extended-shift':
        assert 4 in ans['shifted']
    print(json.dumps(dict(fixture=name,edges=edges,**ans),sort_keys=True))
    summary[ans['branch']]+=1
rng=random.Random(328113)
for W in range(5,21):
    for j in range(15):
        n=8*W-j%3
        edges=[[rng.randrange(i),i] for i in range(1,n)]
        tree=tree_from_edges(n,edges)
        ans=covering(tree,W)
        audit(n,edges,ans)
        summary[ans['branch']]+=1
print(json.dumps(dict(verified=sum(summary.values()),branches=summary),sort_keys=True))
