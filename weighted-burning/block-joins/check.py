#!/usr/bin/env python3
"""Verify the local joins and the reviewed conditional lambda-five examples."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import Counter
from itertools import product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
P4=((0,1),(1,2),(2,3))
STAR=((0,1),(0,2),(0,3))
P3=((0,1),(1,2))
SHAPES=(P4,STAR)

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def integer(value):
    require(type(value) is int,'Expected an exact integer.')
    return value

def integers(values):
    require(type(values) is list,'Expected a list of integers.')
    return [integer(x) for x in values]

def unique_ints(values, label):
    result=integers(values)
    require(len(set(result))==len(result),f'Duplicate {label}.')
    return result

def add(shape,offset):
    return {(u+offset,v+offset) for u,v in shape}

def edge(u,v):
    return (min(u,v),max(u,v))

def by_id(rows, inventory):
    require(type(rows) is list,'Expected a list of cases.')
    found={}
    for row in rows:
        require(type(row) is dict and type(row.get('id')) is str,'Invalid case ID.')
        key=row['id']
        require(key in inventory and key not in found,'Unexpected or duplicate case ID.')
        found[key]=row
    require(found.keys()==inventory.keys(),'Missing case IDs.')
    return found

def flood(graph, centre, active, radius):
    reached={centre}
    for _ in range(radius):
        reached|={q for p in reached for q in graph[p] if q in active}
    return reached

def validate_tree_and_balls(row,expected_n,expected_cost):
    n=integer(row['order'])
    require(n==expected_n,'Wrong graph order.')
    graph=[set() for _ in range(n)]
    edges=set()
    for pair in row['edges']:
        u,v=integers(pair)
        require(0<=u<v<n and (u,v) not in edges,'Invalid edge or duplicate edge.')
        edges.add((u,v))
        graph[u].add(v)
        graph[v].add(u)
    active=set(range(n))
    require(len(edges)==n-1 and flood(graph,0,active,n-1)==active,'Graph is not a tree.')
    costs=[0,0,0]
    covered=set()
    for pair in row['balls']:
        r,p=integers(pair)
        require(0<=r<=2 and 0<=p<n,'Ball is outside the required radius or vertex range.')
        costs[r]+=1
        covered |= flood(graph,p,active,r)
    require(costs==integers(row['cost'])==expected_cost,'Incorrect radius costs.')
    require(covered==active,'Ball cover misses vertices.')
    return graph,edges

def local_inventory():
    result={}
    for a,b in product(range(2),repeat=2):
        for u,v in product(range(4),repeat=2):
            labels=(a,b,u,v)
            result['joined-pair-'+'-'.join(map(str,labels))]=('joined-pair',labels)
        for u,v,t,w in product(range(4),range(4),range(3),range(3)):
            labels=(a,b,u,v,t,w)
            result['separator-'+'-'.join(map(str,labels))]=('separator',labels)
    return result

def check_joins(rows):
    inventory=local_inventory()
    for key,row in by_id(rows,inventory).items():
        kind,labels=inventory[key]
        a,b,u,v,*position=labels
        require(row['kind']==kind and tuple(integers(row['shape']+row['ports']))==labels and
                len(row['shape'])==2,'Join labels do not match the case ID.')
        template=add(SHAPES[a],0)|add(SHAPES[b],4)
        if kind=='joined-pair':
            expected_n,expected_cost=8,[0,1,1]
            template.add(edge(u,4+v))
        else:
            t,w=position
            expected_n,expected_cost=11,[0,2,1]
            template|=add(P3,8)|{edge(u,8+t),edge(4+v,8+w)}
        _,edges=validate_tree_and_balls(row,expected_n,expected_cost)
        require(edges==template,'Graph fails the labelled port attachment.')
    return Counter(kind for kind,_ in inventory.values())

def example_inventory():
    return {f'W{W}-'+('separator' if sep else 'adjacent'):(W,sep)
            for W in range(24,32) for sep in ((False,True) if W%4<2 else (False,))}

def check_examples(rows):
    inventory=example_inventory()
    for key,row in by_id(rows,inventory).items():
        W,separator=inventory[key]
        require(integer(row['W'])==W and row['separator'] is separator,
                'Full case labels do not match the case ID.')
        f,e=divmod(W,4)
        y=e%2
        q=(2*f+3+y) if e<2 else (2*f+5+y)
        N=4*q+(3 if e<2 else 0)
        graph,edges=validate_tree_and_balls(row,8*W+f,[W,W,W])
        blocks=[list(range(4*i,4*i+4)) for i in range(q)]
        terminal=list(range(4*q,N))
        require([integers(x) for x in row['partition']]==blocks and integers(row['terminal'])==terminal,
                'Wrong labelled block partition.')
        require(integers(row['remainder'])==list(range(N)) and integer(row['N'])==N,
                'Wrong labelled remainder.')
        core=set().union(*(add(P4,4*i) for i in range(q)))
        if terminal:
            core|=add(P3,4*q)
        if separator:
            core|={(4*i+i%4,4*q+i%3) for i in range(q)}
        else:
            core|={(4*i+1,4*i+6) for i in range(q-1)}
            if terminal:
                core.add((4*q-3,4*q+1))
        require({(u,v) for u,v in edges if u<N and v<N}==core,'Wrong labelled remainder tree.')
        active=set(range(len(graph)))
        eligible=[]
        donors=[]
        require(len(row['peels'])==W,'Incorrect peel count.')
        debt=0
        surcharge=0
        for i,peel in enumerate(row['peels']):
            root=integer(peel['root'])
            block=set(unique_ints(peel['cells'],'peel vertex'))
            d=integer(peel['debt'])
            require(root in block<=active,'Invalid peel vertex set.')
            reaches=[(u,v) for u in block for v in graph[u]&(active-block)]
            require(len(reaches)==1 and reaches[0][0]==root,'Invalid peel attachment.')
            require(flood(graph,root,block,3)==block,'Invalid peel subtree.')
            degrees=sorted(len(graph[v]&block) for v in block)
            if d==2:
                children=graph[root]&block
                branches=[flood(graph,v,block-{root},2) for v in children]
                require(degrees==[1,1,2,2,2,2,2] and len(branches)==2 and
                        all(len(h)==3 for h in branches) and not (branches[0]&branches[1]) and
                        len(block-flood(graph,root,block,2))==2,'Invalid pure two-arm peel.')
                eligible.append(i)
            else:
                require(d==0 and degrees==[1,1,2,2] and
                        len(flood(graph,root,block,2))==4,'Invalid debt-zero path peel.')
                donors.append(i)
            debt+=d
            surcharge+=len(block)-1-3*d
            active-=block
        require(active==set(range(N)) and (debt,surcharge)==(integer(row['D']),integer(row['F'])),
                'Incorrect peel totals or remainder.')
        remainder=debt-W
        initial=[]
        for i in eligible:
            if remainder<2:
                break
            initial.append(i)
            remainder-=2
        require(remainder==y==integer(row['y']) and
                unique_ints(row['initialSelection'],'initial shift')==initial,'Incorrect bound initial selection.')
        s=len(initial)
        spend=debt-W-y-s
        require(spend==integer(row['initialRadiusOneSpend']),'Incorrect initial radius-one spend.')
        R=W-spend-y
        require(integer(row['R'])==R==W-f+5,'Wrong lambda-five residual radius budget.')
        k=(N-2*R-2*y)//2
        extra=unique_ints(row['added'],'extra shift')
        require(not (set(extra)&set(initial)),'Extra shifts overlap the initial selection.')
        require(len(extra)==k-1+y and set(extra)<=set(eligible),'Invalid extra shift inventory.')
        require(integer(row['donor']) in donors,'Invalid donor.')
        floor=[R-k,y+2*k]
        reduced=[R-k+1,y+2*(k-1)]
        require(integers(row['floor'])==floor==([q,q+1] if terminal else [q-1,q+1]) and
                integers(row['reduced'])==reduced==([q+1,q-1] if terminal else [q,q-1]) and
                0<=reduced[1]<=W,'Incorrect floor or reduced budgets.')
    return len(inventory)

def read(name):
    return json.loads((ROOT/name).read_text(encoding='utf8'))

def main():
    joins=check_joins(read('joins.json'))
    examples=check_examples(read('examples.json'))
    print(json.dumps({'status':'verified','local_graphs':dict(joins),'full_examples':examples},sort_keys=True))

if __name__=='__main__':
    try:
        main()
    except (KeyError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f'Verification failed. {exc}') from exc
