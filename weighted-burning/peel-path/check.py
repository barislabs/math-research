"""Construct and verify covers for the path-remainder peel theorem."""
if not __debug__:
    raise SystemExit('run without optimisation')
from collections import Counter
from dataclasses import dataclass
from random import Random
import json
from pathlib import Path
import sys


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

class Refusal(ValueError):pass

def check(tree,balls,W):
    active=set(range(len(tree)))
    if any(r not in (0,1,2) or p not in active for r,p in balls):raise Refusal('invalid centre')
    used=Counter(r for r,_ in balls)
    if any(used[k]>W for k in range(3)):raise Refusal('overspent budget')
    covered=set().union(*(ball(tree,p,r,active) for r,p in balls),set())
    if covered!=active:raise Refusal('uncovered vertices')
    return dict(used)

@dataclass
class Peel:
    site:int
    cells:set
    centre:int
    missed:set
    arms:list
    shiftable:bool
    @property
    def d(self):return len(self.missed)
    @property
    def s(self):return len(self.cells)


def peel(tree,p,active):
    arms=[]; seen={p}; sizes=[]
    for q in sorted(tree[p]&active):
        layer=set(); pending=[(p,q)]
        for prev,v in pending:
            assert v not in seen
            seen.add(v);layer.add(v)
            for u in sorted((tree[v]&active)-{prev}):pending.append((v,u))
        assert 1<=len(layer)<=3
        sizes.append(len(layer))
        if len(layer)==3 and len(tree[q]&layer)==1:
            mid=next(iter(tree[q]&layer)); tip=next(iter(layer-{q,mid})); arms.append((q,mid,tip))
    assert seen==active and len(active)>=4
    hit=ball(tree,p,2,active);centre=p
    if len(arms)==1 and len(hit)<5:
        centre=arms[0][0];hit=ball(tree,centre,2,active)
    missed=active-hit;d=len(missed);s=len(active)
    assert 2*len(hit)>=8+d and len(hit)>=1+2*d
    assert s>=1+3*d
    eligible=d>=2 and s<=3*d+2
    if eligible:
        assert len(arms)==d and {a[-1] for a in arms}==missed
    elif d:
        assert s>=3*d+3
    return Peel(p,active,centre,missed,arms,eligible)


def path_order(tree,vertices):
    if not vertices:return []
    start=next((p for p in sorted(vertices) if len(tree[p]&vertices)<=1),None)
    if start is None:return None
    seen={start};order=[start]
    for p in order:
        n=(tree[p]&vertices)-seen
        if len(n)>1:return None
        seen|=n;order+=sorted(n)
    return order if seen==vertices else None


def intervals(order,budget):
    result=[];i=0
    for radius in (2,1,0):
        for _ in range(budget[radius]):
            if i==len(order):return result
            end=min(i+2*radius+1,len(order))
            result.append((radius,order[(i+end-1)//2]));i=end
    assert i==len(order)
    return result


def cover_fewer(tree,W,peels,remaining):
    k=len(peels)
    N=len(remaining)
    assert N<=3
    if not peels:
        balls=[(2,min(remaining))]
        return {'mode':'no-peels','balls':balls,'used':check(tree,balls,W)}
    delta=int(N>=2)
    D=sum(p.d for p in peels)
    q=max(0,D+delta-2*W-(W-k))
    eligible=sorted((p.d,i) for i,p in enumerate(peels) if p.shiftable)
    assert len(eligible)>=2*q
    shifted={i for _,i in eligible[:q]}
    balls=[]
    pairs=[]
    misses=[]
    for i,p in enumerate(peels):
        if i in shifted:
            first,*others=p.arms
            balls.append((2,first[0]))
            pairs.extend(mid for _,mid,_ in others)
        else:
            balls.append((2,p.centre))
            misses.extend(sorted(p.missed))
    if N==1:
        assert remaining<=ball(tree,balls[-1][1],2,set(range(len(tree))))
    if delta:
        balls.append((2,min(remaining)))
    if q:
        assert len(misses)>=W
    paid=min(W,len(misses))
    balls.extend((0,p) for p in misses[:paid])
    positive=pairs+misses[paid:]
    assert len(positive)<=2*W-k-delta
    promotions=max(0,len(positive)-W)
    balls.extend((2 if i<promotions else 1,p) for i,p in enumerate(positive))
    return {'mode':'fewer-peels-shifted' if q else 'fewer-peels',
            'W':W,'k':k,'D':D,'N':N,'shifted':sorted(shifted),
            'armPairs':len(pairs),'promotedArmPairs':min(len(pairs),promotions),
            'positiveRadiusTwo':promotions,'swapped':[],
            'balls':balls,'used':check(tree,balls,W)}


def construct(tree,W,peels,remaining):
    k=len(peels);N=len(remaining);T=W//2
    D=sum(p.d for p in peels);L=sum(p.s-4 for p in peels);F=sum(p.s-1-3*p.d for p in peels)
    assert W>=1 and len(tree)<=8*W+T and 0<=k<=W
    assert len(set().union(*(p.cells for p in peels),remaining))==len(tree)==N+sum(p.s for p in peels)
    if k<W:
        return cover_fewer(tree,W,peels,remaining)
    order=path_order(tree,remaining)
    if order is None:
        raise Refusal("the remainder after W peels must be a path")
    shifted=set();swapped=set()
    if D<=W:
        a=max(0,T+D-L)
        order_four=[i for i,p in enumerate(peels) if p.s==4]
        assert a<=min(len(order_four),W-D)
        swapped=set(order_four[:a]);mode='low-debt'
    else:
        y=D-W
        for i,p in sorted(enumerate(peels),key=lambda pair:pair[1].d):
            if p.shiftable and p.d<=y:
                shifted.add(i);y-=p.d
        assert all(i in shifted or not p.shiftable or p.d>y for i,p in enumerate(peels))
        p=len(shifted)
        remaining_R=2*W-D+p
        assert F+3*p>=W+T-1 and N<=3*remaining_R+1 and remaining_R>=0
        if N>3*remaining_R:
            extra=next(i for i,q in enumerate(peels) if i not in shifted and q.shiftable and q.d==y+1)
            shifted.add(extra)
            mode='high-debt-extra-shift'
        else:mode='high-debt'
    balls=[];debts=[]
    for i,p in enumerate(peels):
        if i in swapped:
            v=max(sorted(p.cells),key=lambda q:len(ball(tree,q,1,p.cells)))
            local=[(1,v)]
            unpaid=sorted(p.cells-ball(tree,v,1,p.cells));assert len(unpaid)<=1
            local.extend((0,q) for q in unpaid)
        elif i in shifted:
            first,*others=p.arms
            local=[(2,first[0]),*((1,m) for _,m,_ in others)]
        else:local=[(2,p.centre)]
        paid=set().union(*(ball(tree,v,r,p.cells) for r,v in local))
        if i in shifted or i in swapped:assert paid==p.cells
        debts+=sorted(p.cells-paid);balls+=local
    for q in debts:
        values=Counter(rad for rad,_ in balls)
        rad=next(i for i in (0,1,2) if values[i]<W)
        balls.append((rad,q))
    charge=Counter(rad for rad,_ in balls)
    budget=[W-charge[i] for i in range(3)]
    assert N<=sum((2*i+1)*budget[i] for i in range(3))
    balls+=intervals(order,budget)
    return {'mode':mode,'W':W,'k':k,'D':D,'L':L,'N':N,'shifted':sorted(shifted),'swapped':sorted(swapped),'budget':budget,'balls':balls,'used':check(tree,balls,W)}


def fixture(core,specs):
    tree=[set(row) for row in core] or [set()]
    rem=set(range(len(core)));starts=[]
    def edge(u):
        v=len(tree);tree[u].add(v);tree.append({u});return v
    for i,counts in enumerate(specs):
        q=edge(i%max(1,len(core))) if rem else (edge(starts[0][0]) if starts else 0)
        cells={q}
        for j,n in enumerate(counts):
            for _ in range(n):
                a=edge(q);cells.add(a)
                if j in (1,2,3):
                    b=edge(a);cells.add(b)
                    if j==2:cells.add(edge(a))
                    if j==3:cells.add(edge(b))
        starts.append((q,cells))
    return tree,[peel(tree,q,s) for q,s in starts],rem


def path(n):
    return [{j for j in (i-1,i+1) if 0<=j<n} for i in range(n)]

def cover(data):
    n, W, edges = data['n'], data['W'], data['edges']
    if type(n) is not int or type(W) is not int or W < 1 or not 1 <= n <= 8*W+W//2:
        raise Refusal('expected integers W >= 1 and 1 <= n <= 8W + floor(W/2)')
    if len(edges) != n-1:
        raise Refusal('a tree on n vertices needs n-1 edges')
    tree = [set() for _ in range(n)]
    for a, b in edges:
        if any(type(p) is not int or p not in range(n) for p in (a,b)) or a == b or b in tree[a]:
            raise Refusal('expected distinct edges between tree vertices')
        tree[a].add(b)
        tree[b].add(a)
    seen = {0}
    pending = [0]
    for p in pending:
        fresh = tree[p] - seen
        seen.update(fresh)
        pending.extend(fresh)
    if len(seen) != n:
        raise Refusal('the input tree must be connected')
    blocks, rest = partition(tree, set(range(n)), 4, W)
    return construct(tree, W, [peel(tree,p,active) for p,active in blocks], rest)


def self_test():
    checks=0
    for W in range(1,97):
        f=W//2
        for r in range(1,W+1):
            k=W-r
            for N in range(4):
                delta=int(N>=2)
                beta=3*delta-N
                for q in range(1,(W+f-2*r+beta)//3+1):
                    D=2*W+r-delta+q
                    e=(W-f+3*q-beta+1)//2
                    assert q<=W-f-1 and e>=2*q and q*D//e<=D-W
                    if e<=k and 3*D+k+N<=8*W+f:
                        checks+=1

    exemplars={}
    counts=Counter(); rng=Random(337)
    for W in range(1,33):
        for _ in range(260):
            k=rng.randrange(max(1,W-5),W+1)
            specs=[]
            for _ in range(k):
                j=rng.randrange(8)
                specs.append([(0,0,0,1),(4,0,0,0),(3,0,0,1),(0,0,0,2),
                              (1,0,0,3),(0,0,0,4),(0,1,1,1),(0,0,0,5)][j])
            S=sum(1+sum((1,2,3,3)[i]*v for i,v in enumerate(x)) for x in specs)
            n=8*W+W//2-S
            if n<0:continue
            n=min(n,3) if k<W else n
            tree,parts,rest=fixture(path(n),specs)
            result=construct(tree,W,parts,rest)
            counts[result['mode']]+=1
            prior=exemplars.get(result['mode'])
            if prior is None or len(result['shifted'])+len(result['swapped'])>len(prior['shifted'])+len(prior['swapped']):
                exemplars[result['mode']]=result

    # The former exceptional cases use spare positive-radius balls.
    for W,d in [(2,[5]),(6,[8,8])]:
        tree,parts,rest=fixture(path(1),[(0,0,0,n) for n in d])
        exact=construct(tree,W,parts,rest)
        assert exact['mode']=='fewer-peels' and exact['positiveRadiusTwo']>0
        counts[exact['mode']]+=1
        exemplars[f'singleton-W{W}']=exact
    # This positive-q kit needs a radius-two ball on an uncovered arm pair.
    W,N=4,2
    tree,parts,rest=fixture(path(N),[(0,0,0,5)]*2)
    exact=construct(tree,W,parts,rest)
    assert exact['promotedArmPairs']>0
    counts[exact['mode']]+=1
    exemplars['arm-pair-promotion']=exact
    no_peels=cover({'n':3,'W':2,'edges':[[0,1],[1,2]]})
    assert no_peels['mode']=='no-peels'
    counts[no_peels['mode']]+=1

    # A common validator rejects both missing coverage and an overspent radius.
    for balls,want in [([(0,0)],'uncovered vertices'), ([(1,0)]*5,'overspent budget'),
                       ([(2,10)],'invalid centre')]:
        try:check(path(10),balls,4)
        except Refusal as exc:assert str(exc)==want
        else:raise AssertionError('damage passed')
    valid=cover({'n':8,'W':1,'edges':[[i,i+1] for i in range(7)]})
    assert valid['N']==4 and sum(valid['used'].values())<=3
    try:
        cover({'n':8,'W':1,'edges':[[0,i] for i in (1,2,3,4)]+[[1,j] for j in (5,6,7)]})
    except Refusal as exc:
        assert str(exc)=='the remainder after W peels must be a path'
    else:
        raise AssertionError('a branched remainder passed the hypotheses')
    return {'arithmeticChecks':checks,'constructed':counts,
            'rejectedCoverControls':3,'rejectedHypothesisControls':1,'examples':exemplars}

if __name__ == '__main__':
    if sys.version_info[:3] != (3,12,14):
        raise SystemExit('Use Python 3.12.14.')
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python3.12 -B check.py [TREE.json]')
    try:
        result = self_test() if len(sys.argv) == 1 else cover(json.loads(Path(sys.argv[1]).read_text()))
    except Refusal as exc:
        raise SystemExit(str(exc)) from None
    print(json.dumps(result, sort_keys=True))
