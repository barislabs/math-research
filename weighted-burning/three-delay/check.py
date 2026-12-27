"""Construct and test radius-2/1/0 covers on trees with separate budgets."""
from collections import Counter, deque
from itertools import combinations, product
import heapq
import random

if not __debug__:
    raise SystemExit("Assertions must be enabled. Run python -B check.py.")

def levels(tree, root, active):
    parent = {root: None}
    order = [root]
    for u in order:
        for v in sorted(tree[u] & active):
            if v not in parent:
                parent[v] = u
                order.append(v)
    assert len(order) == len(active)
    return order, parent

def ball(tree, start, radius, active):
    seen = {start}
    boundary = {start}
    for _ in range(radius):
        boundary = set().union(*(tree[u] & active for u in boundary)) - seen
        seen |= boundary
    return seen

def partition(tree, active, minimum, limit=None):
    active = set(active)
    blocks = []
    while len(active) >= minimum and (limit is None or len(blocks)<limit):
        order, parent = levels(tree,min(active), active)
        members = {p: {p} for p in order}
        for p in reversed(order):
            part=members[p]
            if len(part)>=minimum:
                blocks.append((p,part))
                active -= part
                break
            members[parent[p]].update(part)
    return blocks,active

def check_cover(tree, active, groups, caps):
    hit=set()
    for radius, centres in groups.items():
        assert len(centres)<=caps[radius]
        for p in centres:
            assert p in active
            hit.update(ball(tree,p,radius,active))
    assert hit==active

def two(tree, active, R, B):
    assert len(active)<=min(3*R+B,2*R+2*B,(10*R+5*B+4)//4)
    groups={1:[],0:[]}
    if R==0:
        groups[0]=sorted(active)
        check_cover(tree,active,groups,{1:R,0:B})
        return groups,'singletons'
    if len(active)<=2:
        if active:
            groups[1]=[min(active)]
        check_cover(tree,active,groups,{1:R,0:B})
        return groups,'small'
    blocks,remain=partition(tree,active,3)
    if remain:
        root,last=blocks[-1]
        assert tree[root] & remain
        blocks[-1]=(root,last|remain)
    shapes=[]
    for p,S in blocks:
        if len(S)==3:
            p=next(v for v in S if len(tree[v]&S)==2)
        middle=[]
        leaves=[]
        for q in sorted(tree[p]&S):
            deeper=(tree[q]&S)-{p}
            if deeper:
                assert len(deeper)==1
                middle.append(q)
            else:
                leaves.append(q)
        assert len(S)==1+2*len(middle)+len(leaves)
        shapes.append((p,S,middle,leaves))
    if len(shapes)>=R:
        groups[1]=[r[0] for r in shapes[:R]]
        branch='many'
    else:
        remaining=R-len(shapes)
        choices={p:[p] for p,S,mid,leaves in shapes}
        branch='all'
        pure=sorted((len(mid),p,mid) for p,S,mid,leaves in shapes if not leaves)
        for a,p,mid in pure:
            if a-1>remaining:
                choices[p]=[p]+mid[:remaining]
                remaining=0
                branch='partial'
                break
            choices[p]=mid
            remaining-=a-1
        groups[1]=[q for v in choices.values() for q in v]
        while len(groups[1])<R:
            covered=set().union(*(ball(tree,p,1,active) for p in groups[1]))
            if covered==active:
                break
            groups[1].append(min(active-covered))
    hit=set().union(*(ball(tree,p,1,active) for p in groups[1]))
    groups[0]=sorted(active-hit)
    check_cover(tree,active,groups,{1:R,0:B})
    return groups,branch

def three(tree, W):
    active=set(range(len(tree)))
    n=len(active)
    assert n<=31*W//4+1
    blocks,survivor=partition(tree,active,4,W)
    k,N=len(blocks),len(survivor)
    shapes=[]
    D=0
    for root,S in blocks:
        arms=[]
        for child in sorted(tree[root]&S):
            for grandchild in sorted((tree[child]&S)-{root}):
                for tip in sorted((tree[grandchild]&S)-{child}):
                    arms.append((child,grandchild,tip))
        direct=B2=ball(tree,root,2,S)
        centre=root
        if len(arms)==1 and len(direct)<5:
            centre=arms[0][0]
            B2=ball(tree,centre,2,S)
        missed=S-B2
        d=len(missed)
        assert 2*len(B2)>=8+d and len(B2)>=1+2*d
        pure = d in (2,3) and len(S)==1+3*d
        if pure:
            assert len(arms)==d and set().union(*(set(a) for a in arms))==S-{root}
        D+=d
        shapes.append(dict(root=root,S=S,centre=centre,missed=missed,d=d,pure=pure,arms=arms))
    radius={2:[],1:[],0:[]}
    shifted=[]
    q=y=0
    X=None
    cover2=None
    if k==W:
        X=N-4*W+2*D
        q=max(0,(X+1)//2)
        pure=[i for i,a in enumerate(shapes) if a['pure'] and a['d']==2]
        assert q<=len(pure) and 2*q<=D
        shifted=pure[:q]
    else:
        delta=int(N>0)
        assert N<=3
        y=max(0,D+delta-2*W-(W-k))
        cats=[i for i,a in enumerate(shapes) if a['pure']]
        assert y<=len(cats)
        shifted=cats[:y]
    debts=[]
    for i,shape in enumerate(shapes):
        if i in shifted:
            a0,*rest=shape['arms']
            radius[2].append(a0[0])
            radius[1].extend(arm[1] for arm in rest)
            covered=ball(tree,a0[0],2,shape['S'])
            covered|=set().union(*(ball(tree,arm[1],1,shape['S']) for arm in rest))
            assert covered==shape['S']
        else:
            radius[2].append(shape['centre'])
            debts.extend(sorted(shape['missed']))
    if k==W:
        if len(debts)>W:
            radius[0]=debts[:W]
            radius[1].extend(debts[W:])
            R=W-len(radius[1])
            assert N<=2*R
            if N==1:
                assert R>0
                radius[1].append(min(survivor))
            elif N>=2:
                order,parent=levels(tree,min(survivor),survivor)
                side=[set(),set()]
                color={}
                for p in order:
                    color[p]=1-color[parent[p]] if parent[p] is not None else 0
                    side[color[p]].add(p)
                radius[1].extend(sorted(min(side,key=len)))
            branch='full-excess'
        else:
            radius[0]=debts
            R,B=W-len(radius[1]),W-len(radius[0])
            addition,cover2=two(tree,survivor,R,B)
            radius[1].extend(addition[1])
            radius[0].extend(addition[0])
            branch='full-mixed'
    else:
        if survivor:
            radius[2].append(min(survivor))
        for r in (0,1,2):
            count=W-len(radius[r])
            assert count>=0
            radius[r].extend(debts[:count])
            debts=debts[count:]
        assert not debts
        branch='short-shift' if y else 'short-individual'
    check_cover(tree,active,radius,{r:W for r in radius})
    return {'W':W,'n':n,'k':k,'N':N,'D':D,'X':X,'q':q,'y':y,'branch':branch,
            'cover2_branch':cover2,'blocks_shifted':shifted,'centres':radius}

def prufer(seq,n):
    g=[set() for _ in range(n)]
    if n==1:
        return g
    degree=[1]*n
    for u in seq:
        degree[u]+=1
    queue=[u for u in range(n) if degree[u]==1]
    heapq.heapify(queue)
    for u in seq:
        v=heapq.heappop(queue)
        g[u].add(v)
        g[v].add(u)
        degree[u]-=1
        if degree[u]==1:
            heapq.heappush(queue,u)
    a,b=queue
    g[a].add(b)
    g[b].add(a)
    return g

def masks(tree, r):
    S=set(range(len(tree)))
    return [sum(1<<p for p in ball(tree,i,r,S)) for i in S]

def exact_three(tree,W):
    tiny=(1<<len(tree))-1
    terms=[]
    for r in (1,2):
        rel=set()
        for c in combinations(masks(tree,r), min(W,len(tree))):
            m=0
            for x in c:
                m|=x
            rel.add(m)
        terms.append(rel)
    return any((tiny^(i|j)).bit_count()<=W for i in terms[0] for j in terms[1])

def chain_blocks(counts,N):
    k=sum(counts)
    g=[set() for _ in range(N+k)]
    def add(a,b):
        g[a].add(b);g[b].add(a)
    for p in range(N+k-1):
        add(p,p+1)
    i=N
    for count,arms in zip(counts,[(1,1,1),(2,3),(3,3),(3,3,3)]):
        for _ in range(count):
            for length in arms:
                p=i
                for _ in range(length):
                    v=len(g)
                    g.append(set())
                    add(p,v)
                    p=v
            i+=1
    return g

def fixtures():
    selected={}
    for W in range(1,17):
        for k in range(1,W+1):
            for b in range(k+1):
                for c in range(k-b+1):
                    for d in range(k-b-c+1):
                        a=k-b-c-d
                        D=b+2*c+3*d
                        for N in range(0,5 if k==W else 4):
                            n=4*a+6*b+7*c+10*d+N
                            if n>31*W//4+1:
                                continue
                            X=N-4*W+2*D
                            q=max(0,(X+1)//2)
                            y=max(0,D+int(N>0)-2*W-(W-k))
                            tags=set()
                            if k==W and q:
                                tags.add('full-excess-shift' if D-2*q>W else 'full-mixed-shift')
                                tags|={f'full-shift-N{N}'} if N in (0,1) else set()
                                if X%2:
                                    tags.add('odd-X')
                            if k<W and y:
                                tags.add('short-shift')
                                tags|={f'short-shift-N{N}'} if N in (0,1) else set()
                            if k==W and N==1 and D>W and q==0:
                                tags.add('full-excess-N1')
                            if n == 31*W//4+1:
                                if k==W:
                                    tags.add('extra-vertex-full-excess' if D-2*q>W else 'extra-vertex-full-mixed')
                                elif y:
                                    tags.add('extra-vertex-short-shift')
                                    if N in (0,1):
                                        tags.add(f'extra-vertex-short-N{N}')
                            if tags-set(selected):
                                tree=chain_blocks((a,b,c,d),N)
                                result=three(tree,W)
                                assert (result['D'],result['N'],result['k'],result['q'],result['y'])==(D,N,k,q if k==W else 0,y if k<W else 0)
                                result.update(tree=[sorted(s) for s in tree],template_counts=[a,b,c,d])
                                for tag in tags-set(selected):
                                    selected[tag]=result
        need={'full-excess-shift','full-mixed-shift','odd-X','full-shift-N0','full-shift-N1',
              'short-shift','short-shift-N0','short-shift-N1','full-excess-N1',
              'extra-vertex-full-excess','extra-vertex-full-mixed','extra-vertex-short-shift',
              'extra-vertex-short-N0','extra-vertex-short-N1'}
        if need.issubset(selected):
            break
    assert need.issubset(selected),set(selected)
    return selected

def audit_witness(adjacency, centres, budgets):
    # Solve distances from the demanded vertex, independently of ball construction.
    assert sum(len(a) for a in adjacency) == 2*(len(adjacency)-1)
    for radius,chosen in centres.items():
        assert len(chosen) <= budgets[radius]
    for vertex in range(len(adjacency)):
        queue=deque([vertex])
        distance={vertex:0}
        while queue:
            u=queue.popleft()
            for neighbour in adjacency[u]:
                if neighbour not in distance:
                    distance[neighbour]=distance[u]+1
                    queue.append(neighbour)
        assert len(distance)==len(adjacency)
        assert any(distance[c]<=r for r,chosen in centres.items() for c in chosen)


def main():
    counts=Counter()
    two_branches=Counter()
    two_witnesses={}
    for n in range(1,7):
        for seq in product(range(n),repeat=max(n-2,0)):
            tree=prufer(seq,n)
            for W in (1,2):
                assert exact_three(tree,W)
                result=three(tree,W)
                counts[result['branch']]+=1
            for R in range(4):
                for B in range(5):
                    if n<=min(3*R+B,2*R+2*B,(10*R+5*B+4)//4):
                        ball_sets=masks(tree,1)
                        union_feasible=False
                        for z in combinations(ball_sets,min(n,R)):
                            m=0
                            for w in z: m|=w
                            union_feasible|=(n-m.bit_count()<=B)
                        assert union_feasible
                        centres,branch=two(tree,set(range(n)),R,B)
                        two_branches[branch]+=1
                        two_witnesses.setdefault(branch,dict(R=R,B=B,tree=[sorted(t) for t in tree],centres=centres))
    rng=random.Random(6031)
    for W in range(2,14):
        for _ in range(30):
            n=rng.randrange(1,31*W//4+2)
            tree=prufer([rng.randrange(n) for _ in range(max(n-2,0))],n)
            counts[three(tree,W)['branch']]+=1
    witness=fixtures()
    reference=[{1,3,5},{0,2},{1},{0,4},{3},{0,6},{5}]
    centres, branch=two(reference,set(range(7)),2,2)
    assert branch=='partial'
    two_branches[branch]+=1
    two_witnesses[branch]=dict(R=2,B=2,tree=[sorted(t) for t in reference],centres=centres)
    assert set(two_witnesses)=={'singletons','small','all','many','partial'}
    path=[{1,3},{0,2},{1},{0,4},{3}]
    centres, branch=two(path,set(range(5)),2,1)
    assert branch=='all' and sorted(centres[1])==[1,3]
    two_witnesses['pure replacement']=dict(R=2,B=1,tree=[sorted(t) for t in path],centres=centres)
    four_arms=[{1,3,5,7},{0,2},{1},{0,4},{3},{0,6},{5},{0,8},{7}]
    assert len(four_arms)>(10*2+5*3)//4
    centres,branch=two(four_arms,set(range(9)),2,3)
    assert branch=='partial'
    two_witnesses['relaxed partial']=dict(R=2,B=3,tree=[sorted(t) for t in four_arms],centres=centres)
    for case in two_witnesses.values():
        audit_witness(case['tree'],case['centres'],{1:case['R'],0:case['B']})
    for case in witness.values():
        audit_witness(case['tree'],case['centres'],{r:case['W'] for r in range(3)})
    print(f"Checked {sum(counts.values())} three-radius constructions, with exact comparisons through order six.")
    print(f"Checked {sum(two_branches.values())} unequal-budget cases across all five branches.")
    print(f"Verified {len(witness)} boundary checks and seven unequal-budget witnesses by independent distances.")
    print("The three-radius cover holds through floor(31W/4)+1 vertices.")

if __name__=='__main__':
    main()
