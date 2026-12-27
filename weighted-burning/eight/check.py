from argparse import ArgumentParser
from collections import deque
import json

if not __debug__:
    raise SystemExit("Run the checker with assertions enabled.")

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

def two_shapes(tree, active):
    blocks, rest = partition(tree, active, 3)
    if rest:
        p, s = blocks[-1]
        assert tree[p] & rest
        blocks[-1]=(p,s|rest)
    result=[]
    for p,s in blocks:
        if len(s)==3:
            p=next(v for v in s if len(tree[v]&s)==2)
        middle=[]
        leaves=[]
        for q in sorted(tree[p]&s):
            after=(tree[q]&s)-{p}
            if after:
                assert len(after)==1 and not (tree[next(iter(after))]&s)-{q}
                middle.append(q)
            else:
                leaves.append(q)
        assert len(s)==1+2*len(middle)+len(leaves)
        result.append((p,s,middle,leaves))
    return result


def cover_small(tree, s, radius):
    return next(p for p in sorted(s) if ball(tree,p,radius,s)==s)


def two(tree, active, R, B, shapes=None):
    assert R>=0 and B>=0 and len(active)<=min(3*R+B,2*R+2*B)
    if not R:
        assert len(active)<=B
        return {1:[],0:sorted(active)}
    if len(active)<=2:
        return {1:[min(active)] if active else [],0:[]}
    if shapes is None:
        shapes=two_shapes(tree,active)
    assert set().union(*(s for _,s,_,_ in shapes))==active
    pure=sorted((len(mid),p,mid) for p,_,mid,leaves in shapes if not leaves)
    assert not pure or 4*len(active)<=10*R+5*B+4
    if len(shapes)>=R:
        centres=[p for p,_,_,_ in shapes[:R]]
    else:
        remaining=R-len(shapes)
        choices={p:[p] for p,_,_,_ in shapes}
        for a,p,mid in pure:
            if a-1>remaining:
                choices[p]=[p]+mid[:remaining]
                break
            choices[p]=mid
            remaining-=a-1
        centres=[q for cs in choices.values() for q in cs]
        while len(centres)<R:
            covered=set().union(*(ball(tree,p,1,active) for p in centres))
            if covered==active:
                break
            centres.append(min(active-covered))
    hit=set().union(*(ball(tree,p,1,active) for p in centres))
    result={1:centres,0:sorted(active-hit)}
    check_cover(tree,active,result,{1:R,0:B})
    return result


def peel_shapes(tree, W):
    blocks, remainder=partition(tree,set(range(len(tree))),4,W)
    shapes=[]
    for p,s in blocks:
        arms=[]
        for child in sorted(tree[p]&s):
            for grandchild in sorted((tree[child]&s)-{p}):
                for tip in sorted((tree[grandchild]&s)-{child}):
                    arms.append((child,grandchild,tip))
        hit=ball(tree,p,2,s)
        centre=p
        if len(arms)==1 and len(hit)<5:
            centre=arms[0][0]
            hit=ball(tree,centre,2,s)
        missed=s-hit
        d=len(missed)
        assert 2*len(hit)>=8+d and len(hit)>=1+2*d
        eligible=False
        if d in (2,3,4):
            outside=s-{p}-set().union(*(set(a) for a in arms))
            eligible=len(arms)==d and len(outside)<=1 and all(tree[q]&s=={p} for q in outside)
        if not eligible:
            assert 2*len(s)>=7+5*d
        else:
            assert 2*len(s)>=7+5*d-3
        shapes.append(dict(root=p,cells=s,centre=centre,missed=missed,d=d,pure=eligible and len(s)==1+3*d,
                           shiftable=eligible,arms=arms))
    return shapes,remainder


def covering(tree,W):
    assert W>=1 and 1<=len(tree)<=8*W
    shapes,remainder=peel_shapes(tree,W)
    n,k,N,D=len(tree),len(shapes),len(remainder),sum(s['d'] for s in shapes)
    active=set(range(n))
    result={2:[],1:[],0:[]}
    residual=[]
    swaps=[]
    selected=[]
    loss=0
    if k==W:
        q=max(0,(N-4*W+2*D+1)//2)
        candidates=[i for i,a in enumerate(shapes) if a['pure'] and a['d']==2]
        assert len(candidates)>=q and 2*q<=D
        selected=candidates[:q]
    else:
        delta=int(bool(remainder))
        assert N<=3
        y=max(0,D+delta-2*W-(W-k))
        candidates=[i for i,a in enumerate(shapes) if a['shiftable']]
        assert len(candidates)>=y and 3*y<=W
        selected=sorted(candidates,key=lambda i:-shapes[i]['d'])[:y]
    for i,shape in enumerate(shapes):
        if i in selected:
            first,*rest=shape['arms']
            result[2].append(first[0])
            result[1].extend(a[1] for a in rest)
            hit=ball(tree,first[0],2,shape['cells'])
            for a in rest:
                hit|=ball(tree,a[1],1,shape['cells'])
            assert hit==shape['cells']
        else:
            result[2].append(shape['centre'])
            residual.extend(sorted(shape['missed']))
    if k<W:
        if remainder:
            result[2].append(cover_small(tree,remainder,2))
        for rad in (0,1,2):
            take=W-len(result[rad])
            assert take>=0
            result[rad].extend(residual[:take])
            residual=residual[take:]
        assert not residual
        branch='short-shift' if selected else 'short-individual'
    elif len(residual)>W:
        result[0].extend(residual[:W])
        result[1].extend(residual[W:])
        R=W-len(result[1])
        assert N<=2*R
        if N==1:
            result[1].append(min(remainder))
        elif N>=2:
            order,parents=levels(tree,min(remainder),remainder)
            colour={}
            for p in order:
                colour[p]=(1-colour[parents[p]]) if parents[p] is not None else 0
            sides=[[p for p in order if colour[p]==c] for c in (0,1)]
            result[1].extend(min(sides,key=len))
        branch='full-excess'
    else:
        result[0].extend(residual)
        R,B=W-len(result[1]),W-len(result[0])
        loss=max(0,4*N-10*R-5*B-4)
        shapes2=None
        stopped=False
        if loss:
            assert N>=3
            shapes2=two_shapes(tree,remainder)
            needed=(loss+4)//5
            pure=[shape for shape in shapes2 if not shape[3]]
            four=[sh for sh in shapes if len(sh['cells'])==4]
            assert min(len(four), R, B)>=needed
            for source, target in zip(four[:needed],pure[:needed]):
                p,s,_,_=target
                result[2].remove(source['centre'])
                result[2].append(p)
                area=source['cells']
                centre=next(c for c in sorted(area) if len(ball(tree,c,1,area))>=3)
                result[1].append(centre)
                result[0].extend(sorted(area-ball(tree,centre,1,area)))
                R-=1
                B-=1
                remainder-=s
                shapes2.remove(target)
                swaps.append((source['root'],p))
            stopped=len(pure)<needed
        extra=two(tree,remainder,R,B,shapes2)
        for rad in (1,0):
            result[rad].extend(extra[rad])
        branch='full-mixed-no-pure' if stopped else ('full-mixed-swapped' if swaps else 'full-mixed')
    check_cover(tree,active,result,{r:W for r in result})
    return dict(n=n,W=W,k=k,N=N,D=D,loss=loss,branch=branch,swaps=swaps,
                shifted=[shapes[i]['d'] for i in selected],centres=result)


def tree_from_edges(n, edges):
    if n<1 or len(edges)!=n-1:
        raise ValueError('Expected a connected tree.')
    tree=[set() for _ in range(n)]
    for a,b in edges:
        if not (0<=a<n and 0<=b<n and a!=b and b not in tree[a]):
            raise ValueError('Expected distinct edges between tree vertices.')
        tree[a].add(b)
        tree[b].add(a)
    if len(levels(tree,0,set(range(n)))[0])!=n:
        raise ValueError('Expected a connected tree.')
    return tree


def main():
    p=ArgumentParser()
    p.add_argument('tree', type=argparse_path)
    args=p.parse_args()
    data=json.loads(args.tree.read_text())
    if not 1<=data['n']<=8*data['W']:
        raise SystemExit('Expected 1 <= n <= 8W.')
    tree=tree_from_edges(data['n'],data['edges'])
    print(json.dumps(covering(tree,data['W']),sort_keys=True))


if __name__=='__main__':
    from pathlib import Path as argparse_path
    main()
