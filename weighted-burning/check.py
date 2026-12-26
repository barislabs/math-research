"""Exact maximum closed-neighborhood coverage in trees."""

import argparse
from itertools import combinations


def max_coverage(tree, budget):
    def visit(u,parent):
        children = [visit(v,u) for v in tree[u] if v!=parent]
        result = {}
        for selected in (0,1):
            state = {(selected,False):0} if selected<=budget else {}
            for child in children:
                next_state = {}
                for (used,hit),value in state.items():
                    for child_selected in (0,1):
                        for k,new in child[selected,child_selected].items():
                            if used+k<=budget:
                                key = used+k,hit or child_selected
                                next_state[key] = max(next_state.get(key,-1),value+new)
                state = next_state
            for parent_selected in (0,1):
                row = {}
                for (used,hit),value in state.items():
                    value += bool(parent_selected or selected or hit)
                    row[used] = max(row.get(used,-1),value)
                result[parent_selected,selected] = row
        return result
    root = visit(0,-1)
    return max(max(row.values(),default=0) for (parent,_),row in root.items() if not parent)


def brute(tree,budget):
    closed = [frozenset([u,*row]) for u,row in enumerate(tree)]
    return max(len(frozenset().union(*choice)) for choice in
               combinations(closed,min(budget,len(tree))))


def key(tree):
    """Canonical rooted encodings rooted at the one or two tree centers."""
    if len(tree)==1:
        return ()
    degree = list(map(len,tree))
    leaves = [i for i,d in enumerate(degree) if d==1]
    left = len(tree)
    while left>2:
        left -= len(leaves)
        new = []
        for u in leaves:
            degree[u] = 0
            for v in tree[u]:
                if degree[v]>0:
                    degree[v] -= 1
                    if degree[v]==1:
                        new.append(v)
        leaves = new

    def rooted(u,p):
        return tuple(sorted(rooted(v,u) for v in tree[u] if v!=p))
    return min(rooted(u,-1) for u in leaves)


def orders(max_n):
    layer = {():[[]]}
    for n in range(1,max_n+1):
        yield n,layer
        next_layer = {}
        if n==max_n:
            break
        for tree in layer.values():
            for v in range(n):
                new = [row.copy() for row in tree]+[[v]]
                new[v].append(n)
                next_layer.setdefault(key(new),new)
        layer = next_layer


def path(n):
    return [[x for x in (u-1,u+1) if 0<=x<n] for u in range(n)]


def add_arms(tree,count):
    result = [row.copy() for row in tree]
    for u in range(len(tree)):
        for _ in range(count):
            v = len(result)
            result[u].append(v)
            result += [[u,v+1],[v]]
    return result


def edges(tree):
    return [(u,v) for u,row in enumerate(tree) for v in row if u<v]


def spider_partition(tree):
    """Prune full descendant subtrees, postponing rerooting until after attachment."""
    parent={0:-1}
    order=[0]
    for u in order:
        for v in tree[u]:
            if v!=parent[u]:
                parent[v]=u
                order.append(v)
    retained=set(order)
    blocks=[]
    for u in reversed(order):
        children = [v for v in tree[u] if v!=parent[u] and v in retained]
        arms=[]
        leaves=[]
        for v in children:
            end = [w for w in tree[v] if w!=u and w in retained]
            assert len(end)<=1
            if end:
                arms.append((v,end[0]))
            else:
                leaves.append(v)
        if 1+len(leaves)+2*len(arms)>=3:
            retained.difference_update([u,*leaves,*(v for arm in arms for v in arm)])
            blocks.append((u,leaves,arms))
    if retained:
        assert len(retained)<=2 and blocks
        u,leaves,arms=blocks[-1]
        v=parent[u]
        assert v in retained
        if len(retained)==1:
            leaves.append(v)
        else:
            w,=retained-{v}
            assert w in tree[v]
            arms.append((v,w))
    for i,(u,leaves,arms) in enumerate(blocks):
        if not leaves and len(arms)==1:
            middle,end=arms[0]
            blocks[i]=(middle,[u,end],[])
    return blocks


def cover(tree, centers):
    return centers.union(v for u in centers for v in tree[u])


def greedy(tree, budget):
    if len(tree)<=2:
        return {0},'small tree'
    blocks=spider_partition(tree)
    if len(blocks)>=budget:
        return {u for u,_,_ in blocks[:budget]},'many blocks'
    centers={u for u,_,_ in blocks}
    pure=sorted((len(arms),u,arms) for u,leaves,arms in blocks if not leaves)
    for a,u,arms in pure:
        h=budget-len(centers)
        if a-1<=h:
            centers.remove(u)
            centers.update(v for v,_ in arms)
        else:
            centers.update(v for v,_ in arms[:h])
            return centers,'partial replacement'
    misses=sorted(set(range(len(tree)))-cover(tree,centers))
    centers.update(misses[:budget-len(centers)])
    return centers,'all replacements'


def yu_tree(n):
    """The full and truncated arms in Yu's path-of-roots construction."""
    full,remainder=divmod(n,5)
    core=full+bool(remainder)
    tree=path(core)
    for root in range(core):
        lengths=(2,2) if root<full else ((),(),(1,),(2,),(1,2))[remainder]
        for length in lengths:
            v=root
            for _ in range(length):
                tree[v].append(len(tree))
                tree.append([v])
                v=len(tree)-1
    return tree,set(range(core,n))


def lower_bound(n,w):
    loss=max(0,n-4*w,4*n//5-3*w)
    return n-w-loss


def check_bounds(graph,w):
    chosen,branch=greedy(graph,w)
    assert len(chosen)<=w and len(cover(graph,chosen))>=lower_bound(len(graph),w)
    return branch


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--small',action='store_true')
    modes.add_argument('--full',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        parser.error('Run without -O or PYTHONOPTIMIZE')
    nmax=13 if args.full else 8
    known=[1,1,1,2,3,6,11,23,47,106,235,551,1301]
    checks=0
    brute_checks=0
    branches=set()
    for n,layer in orders(nmax):
        assert len(layer)==known[n-1], (n,len(layer))
        for w in range(1,max(2,(n+1)//2)):
            results=[]
            for tree in layer.values():
                best=max_coverage(tree,w)
                if n<=9:
                    assert best==brute(tree,w)
                    brute_checks+=1
                branches.add(check_bounds(tree,w))
                results.append(best)
            least=min(results)
            if n>= (15*w+3)//4:
                assert least==min(3*w,2*w+(n+4)//5),(n,w,least)
            if n<15*w//4+2:
                assert least>=n-w,(n,w,least)
            else:
                assert least<n-w,(n,w,least)
            checks+=1
        print('tree orders',n,len(layer))
    print('census parameter pairs',checks,'brute comparisons',brute_checks)

    for w in range(1,25 if args.full else 9):
        start=(15*w+3)//4
        obstruction=15*w//4+2
        for n in sorted({start-1,start,obstruction-1,obstruction,obstruction+1,4*w,5*w,5*w+1}):
            construct,noncore=yu_tree(n)
            assert len(construct)==n and len(noncore)==4*n//5
            assert all(len({u,*row}&noncore)<=2 for u,row in enumerate(construct))
            yu=max_coverage(construct,w)
            path_coverage=max_coverage(path(n),w)
            assert path_coverage==min(n,3*w)
            assert yu<=2*w+(n+4)//5
            if n>=start:
                assert min(yu,path_coverage)==min(3*w,2*w+(n+4)//5),(n,w)
            if n>=obstruction:
                assert yu<n-w
            for tree in (construct,path(n)):
                branches.add(check_bounds(tree,w))
        print('threshold boundary',w,obstruction-1,obstruction)
    assert branches=={'small tree','many blocks','all replacements','partial replacement'},branches
    print('Direct proof witnesses, extremal examples and stronger coverage formula passed.')


if __name__=='__main__':
    main()
