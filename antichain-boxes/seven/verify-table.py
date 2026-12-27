from hashlib import sha256
from itertools import product
import json
from pathlib import Path

if not __debug__:
    raise SystemExit('run without optimisation')

def t(n):
    return n*(n+1)//2

checked=0
for qi,qj,fresh,z,j_less in product(range(1,15),range(1,15),range(2),range(2),range(2)):
    if (j_less and qj<qi) or (not j_less and qj>qi):
        continue
    n=qi-1+fresh
    direct=sum((qj+fresh*(qj>=r) if j_less else min(qj,r))-1+z for r in range(1,n+1))
    closed=n*(qj+fresh-1+z) if j_less else t(n)-t(max(n-qj,0))-n*(1-z)
    assert direct==closed
    checked+=1
p=Path('newton-shift-1.json')
a=json.loads(p.read_text())
assert len(a)==43 and all(len(row)==43 and all(v<0 for v in row) for row in a)
assert a==list(map(list,zip(*a)))
expected=json.loads(Path('logs/signs.stdout').read_text())
digest=sha256(json.dumps(a,separators=(',',':')).encode()).hexdigest()
assert digest==expected['sha256']
print(json.dumps({'validatedPairMultiplicities':checked,'newtonNegative':1849,
 'newtonPositive':0,'newtonZero':0,'tableSHA256':digest},sort_keys=True))
