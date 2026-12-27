from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import json
from axis.legacy import distinct, ideals
if not __debug__:
    raise SystemExit('run without optimisation')
expected={
 'axis/axis-grid-1.json':('ffb7af5dee6df238ba178c7e262b7f9d93f988b04dad57b4b474ccb6074899af',43,False),
 'axis/axis-grid-2.json':('e86f02bb51d1a432fcb92d1776cd6e24cf1c6255e7772dc1ef24ed6922e92483',50,False),
 'six/newton-shift-1.json':('000863217fced7117551bceab2d3a021bbaa4fc7acf2f264a9c100d390bd8341',43,True),
 'six/newton-shift-2.json':('66abd98e6bd2d4624c018b948ca4f4999565cb90ee2c938553453efef7f70af8',50,True)}
for p,(pin,n,matrix) in expected.items():
    data=Path(p).read_bytes()
    canonical=data.removesuffix(b'\n')
    assert data==canonical+(b'' if matrix else b'\n')
    tree=json.loads(canonical)
    assert len(tree)==n
    if matrix:
        assert all(len(row)==n for row in tree)
        terms=[v for row in tree for v in row]
    else:
        terms=tree
    assert all(type(v) is int and v<0 for v in terms)
    assert sha256(canonical).hexdigest()==pin
    print(json.dumps({'file':p,'terms':len(terms),'canonical':pin,'fileHash':sha256(data).hexdigest(),'trailingLF':data.endswith(b'\n')}))
rows=[Counter() for _ in range(15)]
for line in Path('axis/types.txt').read_text().splitlines():
    k,r,count=map(int,line.split())
    assert r not in rows[k]
    rows[k][r]=count
for a in (5,6):
    got=[sum(v*comb(a,r) for r,v in row.items()) for row in rows]
    assert got==distinct(a,14)
    print(json.dumps({'independentSide':a,'allDegrees':list(range(15))}))
six=[Counter() for _ in range(15)]
for line in Path('six/rank-counts.txt').read_text().splitlines():
    k,u,v,n=map(int,line.split())
    six[k][u,v]=n
values=[sum(c*comb(6,u)*comb(6,v) for (u,v),c in row.items()) for row in six]
_, independent=next(ideals(6,6,[6],14))
assert values==independent
print(json.dumps({'boundary':[6,6,6],'independentCoefficients':values}))
