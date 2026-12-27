"""Pin both signed grids and reject changed or missing evidence."""
import json
from hashlib import sha256
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit('run without optimisation')

PINS = {
    1:(43,'0792d5f4620f2a2362eb7f4ce42e5827f7c3011e30cc3b6f1e86d26d0a30d139'),
    2:(50,'e25113db6f29f9919a7678bae2c4fe472c049bc0ad71fcab269273aaa63135a2')
}

def check(raw,n,pin):
    if sha256(raw).hexdigest()!=pin:
        raise ValueError('forward-difference digest mismatch')
    grid=json.loads(raw)
    if type(grid) is not list or len(grid)!=n or any(type(r) is not list or len(r)!=n for r in grid):
        raise ValueError('wrong signed grid dimensions')
    if any(type(x) is not int or x>=0 for r in grid for x in r):
        raise ValueError('unexpected signed coefficient')
    if grid!=list(map(list,zip(*grid))):
        raise ValueError('asymmetric signed grid')
    return n*n
counts={}
for shift,(n,pin) in PINS.items():
    raw=Path(f'newton-shift-{shift}.json').read_bytes()
    counts[shift]=check(raw,n,pin)
    data=json.loads(raw)
    for mutation in ('sign','missing'):
        changed=[row[:] for row in data]
        if mutation=='sign':changed[0][0]*=-1
        else:changed.pop()
        encoded=json.dumps(changed,separators=(',',':')).encode()
        try:check(encoded,n,pin)
        except ValueError as ex:assert str(ex)=='forward-difference digest mismatch'
        else:raise AssertionError('mutant passed authentication')
        try:check(encoded,n,sha256(encoded).hexdigest())
        except ValueError as ex:
            assert str(ex)==('unexpected signed coefficient' if mutation=='sign' else 'wrong signed grid dimensions')
        else:raise AssertionError('mutant passed the mathematical gate')
print(json.dumps({'strictlyNegative':counts,'positive':0,'zero':0,'mutationChecks':8}))
