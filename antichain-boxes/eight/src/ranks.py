"""Read the disjoint rank witnesses and check independent finite controls."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import json
import re

from order_ideals import ideals

COUNTS = (1, 1, 2, 5, 10, 17, 30, 46, 70, 98, 133, 177, 236, 293)
LAST_COUNTS = (1, 28, 45, 54, 45, 36, 28, 21, 15, 10, 6, 4)
RANKS = [(f'degree-{d:02}.txt', d, 0 if d == 0 else 1, d, COUNTS[d])
         for d in range(13)]
RANKS += [(f'degree-13-min-{a:02}.txt', 13, a, a, LAST_COUNTS[a-1])
          for a in range(1, 12)]
RANKS += [('degree-13-min-12-13.txt', 13, 12, 13, LAST_COUNTS[-1])]
ROW = re.compile(r'(0|[1-9][0-9]*) (0|[1-9][0-9]*) (0|[1-9][0-9]*) (0|[1-9][0-9]*) ([1-9][0-9]*)')

def require(condition, message):
    if not condition:
        raise ValueError(message)

def read_slice(path, d, lower, upper, expected):
    lines = path.read_text(encoding='ascii').splitlines()
    require(len(lines) == expected, f'{path.name} has the wrong row count')
    result = {}
    previous = None
    for line in lines:
        match = ROW.fullmatch(line)
        require(match, f'{path.name} contains a malformed row')
        k, a, b, c, count = map(int, match.groups())
        key = (k, a, b, c)
        require(k == d and lower <= a <= upper and a <= b <= c <= k and
                (d != 0 or count == 1), f'{path.name} contains an out-of-scope row')
        require(previous is None or previous < key, f'{path.name} has duplicate or unordered keys')
        result[key] = count
        previous = key
    return result

def read_witnesses(folder):
    domains = {(d, a) for _, d, lo, hi, _ in RANKS for a in range(lo, hi+1)}
    require(domains == {(0, 0)} | {(d, a) for d in range(1, 14) for a in range(1, d+1)}
            and len(domains) == sum(hi-lo+1 for _, _, lo, hi, _ in RANKS),
            'Slice scopes do not partition the rank inventory')
    require({p.name for p in folder.iterdir()} == {name for name, *_ in RANKS},
            'Missing or unexpected rank slice')
    data = {}
    for name, d, lo, hi, count in RANKS:
        result = read_slice(folder/name, d, lo, hi, count)
        require(data.keys().isdisjoint(result), f'Duplicate across slices in {name}')
        data.update(result)
    require(tuple(Counter(d for d, *_ in data)[i] for i in range(14)) == COUNTS,
            'Incorrect consolidated inventory')
    return data

def expanded(table):
    layers = [{} for _ in range(14)]
    for (d, a, b, c), count in table.items():
        for key in set(permutations((a, b, c))):
            require(key not in layers[d], 'Duplicate ordered rank tuple')
            layers[d][key] = count
    return layers

def box_coefficients(layers, box):
    a, b, c = box
    return [sum(n*comb(a,i)*comb(b,j)*comb(c,k) for (i,j,k), n in rows.items()) for rows in layers]

def read_tuple_counts(path, width):
    result = {}
    for line in path.read_text().splitlines():
        tokens = line.split()
        require(len(tokens) == width+1 and all(t.isdecimal() for t in tokens),
                f'Invalid count row in {path.name}')
        *index, count = map(int, tokens)
        key = tuple(index)
        require(key not in result and count > 0, f'Duplicate or empty count in {path.name}')
        result[key] = count
    return result

def small_rank(d):
    if d == 0:
        return {(0, 0, 0, 0): 1}
    counts = {}
    for a in range(1, d+1):
        for b in range(a, d+1):
            for c in range(b, d+1):
                items = product(range(a),range(b),range(c))
                count = 0
                for points in combinations(items,d):
                    if tuple(len({p[i] for p in points}) for i in range(3)) != (a,b,c):
                        continue
                    if all(not (all(x<=y for x,y in zip(p,q)) or all(y<=x for x,y in zip(p,q)))
                           for p,q in combinations(points,2)):
                        count += 1
                if count:
                    counts[d,a,b,c] = count
    return counts

def rank_controls(data, table):
    layers = expanded(table)
    for d in range(3):
        require({k:v for k,v in table.items() if k[0]==d} == small_rank(d), f'Degree {d} brute-force ranks')
    projected = Counter()
    for d, layer in enumerate(layers):
        for (a,b,c), n in layer.items():
            projected[d,b,c] += comb(7,a)*n
    require({k:v for k,v in projected.items() if v} == read_tuple_counts(data/'rank-counts-13.txt',3),
            'Side-7 projection differs')
    two = read_tuple_counts(data/'two-distinct.txt',2)
    require({(d,a):n for d,layer in enumerate(layers) for (a,b,c),n in layer.items()
             if b==c==d} == {k:v for k,v in two.items() if k[0]<=13}, 'Two-distinct projection differs')
    full = {}
    for line in (data/'all-distinct.jsonl').read_text().splitlines():
        row=json.loads(line)
        if 'fullyDistinct' in row:
            key=row['degree']
            require(key not in full and 1<=key<=13,'Duplicate or out-of-range distinct degree')
            full[key]=row['fullyDistinct']
    require(full == {d:layers[d][d,d,d] for d in range(1,14)}, 'Fully distinct counts differ')
    fixed = json.loads((data/'fixed-projections.json').read_text())
    require(set(fixed) == {'8','10','12'},'Missing independent high-rank projection')
    for a,rows in fixed.items():
        expected={(b,c):sum(count*comb(int(a),x) for (x,y,z),count in layers[13].items() if y==b and z==c)
                  for b,c in product((12,13),repeat=2)}
        actual={(b,c):value for b,c,value in rows}
        require(len(rows)==len(actual)==4 and actual==expected,f'Side-{a} projected counts differ')
    boxes=[]
    for a,b,heights in ((2,3,[3,4,5]),(3,3,[3,4,5]),(3,4,[4,5])):
        for c,coeffs in ideals(a,b,heights,13):
            require(coeffs == box_coefficients(layers,(a,b,c)),f'Order-ideal control differs at {(a,b,c)}')
            boxes.append((a,b,c))
    return {'rankRows':len(table),'countsByDegree':COUNTS,'sideSevenProjection':True,
            'independentFullyDistinct':True,'independentHighProjections':(8,10,12),'orderIdealControls':boxes}

def write_table(table, path):
    with path.open('x',encoding='ascii') as output:
        for key, count in sorted(table.items()):
            print(*key,count,file=output)

def bareiss(matrix):
    m=[row.copy() for row in matrix]
    sign=last=1
    for i in range(len(m)-1):
        p=next((j for j in range(i,len(m)) if m[j][i]),None)
        if p is None:
            return 0
        if p!=i:
            m[i],m[p]=m[p],m[i]
            sign=-sign
        pivot=m[i][i]
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                q,r=divmod(pivot*m[j][k]-m[j][i]*m[i][k],last)
                require(r==0,'Nonintegral held control')
                m[j][k]=q
        last=pivot
    return sign*m[-1][-1]

def held_value(layers,point):
    c=box_coefficients(layers,point)
    s=[0]
    for k in range(1,14):
        s.append((-1)**(k-1)*k*c[k]+sum((-1)**(j-1)*c[j]*s[k-j] for j in range(1,k)))
    value=bareiss([[s[i+j+1] for j in range(7)] for i in range(7)])
    numerator=factorial(13)**21*value
    a,b,c=point
    q,r=divmod(numerator,(a*b*c)**7)
    require(r==0,'Nonintegral held-value scaling')
    return q
