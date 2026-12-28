#!/usr/bin/env python3
"""Check the boxed antichain certificate, with optional full rank regeneration."""
import sys

if not __debug__ or sys.flags.optimize:
    raise SystemExit('Run Python with assertions enabled.')
sys.dont_write_bytecode = True

from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import file_digest
from pathlib import Path
import json
import re
import resource
import shutil
import subprocess
import time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'src'))
from ranks import (RANKS, expanded, held_value, rank_controls, read_slice,
                   read_witnesses, require, small_rank, write_table)

def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream,'sha256').hexdigest()

def check_manifest():
    root_manifest=ROOT/'SHA256SUMS'
    required={}
    for line in root_manifest.read_text('ascii').splitlines():
        match=re.fullmatch(r'([0-9a-f]{64})  ([A-Za-z0-9._/\-]+)',line)
        require(match,'Malformed SHA256SUMS')
        hash_value,name=match.groups()
        rel=Path(name)
        require(not rel.is_absolute() and '..' not in rel.parts and '/' not in rel.name and
                name==rel.as_posix() and name not in required and name!='SHA256SUMS',
                f'Invalid or duplicate manifest path {name}')
        required[name]=hash_value
    actual=set()
    for p in ROOT.rglob('*'):
        require(not p.is_symlink(),f'Symlink in source tree: {p.relative_to(ROOT)}')
        if p.is_file() and p!=root_manifest:
            actual.add(p.relative_to(ROOT).as_posix())
    require(actual==set(required),'Manifest and file inventory differ')
    for name,hash_value in required.items():
        require(digest(ROOT/name)==hash_value,f'SHA256 mismatch for {name}')
    return len(required)

def check_provenance(data,table):
    record=json.loads((data/'provenance.json').read_text())
    from hashlib import sha256
    content=''.join(' '.join(map(str,(*key,count)))+'\n' for key,count in sorted(table.items()))
    require(record['rows']==len(table) and sha256(content.encode()).hexdigest()==record['canonicalAllTypesSHA256'],
            'Consolidated rank provenance mismatch')
    frozen=json.loads((data/'fixed-projections.json').read_text())
    require(set(record['projectionReceipts'])==set(frozen)=={'8','10','12'},'Projection receipt inventory differs')
    for side,item in record['projectionReceipts'].items():
        path=data/f'projection-receipts/side-{side}.txt'
        require(item['exit']==0 and item['receipt']==path.relative_to(data).as_posix() and
                digest(path)==item['stdoutSHA256'],f'Projection receipt pin differs for side {side}')
        rows=[list(map(int,line.split())) for line in path.read_text().splitlines()]
        require(all(row==[0,0,0,1] or row[0]==13 for row in rows),f'Unexpected projection row for side {side}')
        require([r[1:] for r in rows if r[0]==13]==frozen[side],f'Projection stdout values differ for side {side}')


def validate_reference(path):
    count=0
    with path.open('rb') as file:
        for line in file:
            require(re.fullmatch(rb'-[1-9][0-9]*\n',line),
                    f'Invalid or nonnegative tensor coefficient at row {count+1}')
            count+=1
    require(count==43**3,'Wrong number of tensor coefficients')
    return count

def set_limit():
    limit=768*1024**2
    resource.setrlimit(resource.RLIMIT_AS,(limit,limit))

def execute(work,logs,name,args,timeout=180):
    meta={'argv':[str(a) for a in args], 'startedUTC':datetime.now(timezone.utc).isoformat()}
    start=time.monotonic()
    with (logs/f'{name}.stdout').open('xb') as stdout, (logs/f'{name}.stderr').open('xb') as stderr:
        try:
            result=subprocess.run(args,cwd=work,stdout=stdout,stderr=stderr,timeout=timeout,
                                  check=True,preexec_fn=set_limit)
            meta['exit']=result.returncode
        except subprocess.CalledProcessError as exc:
            meta['exit']=exc.returncode
            raise RuntimeError(f'{name} exited {exc.returncode}. See the command logs.') from exc
        except subprocess.TimeoutExpired as exc:
            meta['exit']='timeout'
            raise RuntimeError(f'{name} exceeded its {timeout}s timeout.') from exc
        except OSError as exc:
            meta['exit']='could not start'
            raise RuntimeError(f'{name} could not start: {exc}') from exc
        finally:
            meta['seconds']=round(time.monotonic()-start,6)
            meta['maxChildRSSKiBSoFar']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            (logs/f'{name}.json').write_text(json.dumps(meta,sort_keys=True)+'\n')

def compile_counter(work,logs,name,package_source,libs=()):
    exe=work/name
    execute(work,logs,'compile-'+name,
            ['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',
             str(ROOT/'src'/package_source),*libs,'-o',str(exe)])
    return exe

def regenerate(work,logs,witness):
    rank_dir=work/'regenerated-slices'
    rank_dir.mkdir()
    counter=compile_counter(work,logs,'rank-count','rank-count.cc')
    table={}
    for name,d,lo,hi,expected in RANKS:
        path=rank_dir/name
        if d<=2:
            write_table(small_rank(d),path)
        else:
            tag=path.stem
            execute(work,logs,tag,[counter,str(d),str(lo),str(hi)],timeout=180)
            shutil.copyfile(logs/(tag+'.stdout'),path)
        observed=read_slice(path,d,lo,hi,expected)
        require(observed=={key:n for key,n in witness.items() if key[0]==d and lo<=key[1]<=hi},
                f'Regenerated slice differs: {name}')
        require(table.keys().isdisjoint(observed),f'Overlapping regenerated slice: {name}')
        table.update(observed)
    require(table==witness,'Regenerated rank census disagrees')
    return table

def tensor_checks(work,logs,table,frozen):
    primary=work/'primary'
    independent=work/'independent'
    primary.mkdir()
    independent.mkdir()
    for d in (primary,independent):
        write_table(table,d/'all-types.txt')
    shutil.copyfile(frozen,independent/'reference.txt')
    shutil.copyfile(ROOT/'data'/'held.txt',independent/'held.txt')
    base=compile_counter(primary,logs,'tensor-primary','tensor-primary.cc',('-lgmpxx','-lgmp'))
    alt=compile_counter(independent,logs,'tensor-independent','tensor-independent.cc',('-lgmpxx','-lgmp'))
    execute(primary,logs,'tensor-primary',[base])
    primary_summary=json.loads((logs/'tensor-primary.stdout').read_text())
    require(primary_summary['negativeNewton']==79507 and primary_summary['positiveNewton']==0
            and primary_summary['zeroNewton']==0 and primary_summary['sortedGridEvaluations']==14190,
            'Primary tensor sign or grid count failed')
    validate_reference(primary/'newton.txt')
    require(digest(primary/'newton.txt')==digest(frozen),'Primary tensor differs from certificate')
    execute(independent,logs,'tensor-independent',[alt])
    lines=(logs/'tensor-independent.stdout').read_text().splitlines()
    require(len(lines)==2 and lines[1]=='Held off-grid comparisons: 4. Positive Vandermonde control passed.',
            'Independent control receipt missing')
    summary=json.loads(lines[0])
    require(summary=={'gridMinimum':7,'gridMaximum':49,'sortedEvaluations':14190,
                      'shiftedMinimum':8,'shiftedMaximum':50,'compared':79507,'negative':79507,'mismatches':0},
            'Independent tensor receipt differs')

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=('fast','full'))
    parser.add_argument('output',type=Path)
    options=parser.parse_args()
    out=options.output.resolve()
    require(not out.is_relative_to(ROOT),'Put output in a new directory outside the source tree')
    started=time.monotonic()
    entries=check_manifest()
    frozen=ROOT/'data'/'reference.txt'
    count=validate_reference(frozen)
    table=read_witnesses(ROOT/'data'/'ranks')
    check_provenance(ROOT/'data',table)
    controls=rank_controls(ROOT/'data',table)
    held=[list(map(int,line.split())) for line in (ROOT/'data'/'held.txt').read_text().splitlines()]
    require(len(held)==4 and all(len(r)==4 and min(r[:3])>=8 and max(r[:3])>50 for r in held),
            'Held inventory must contain four off-grid boxes')
    ordered=expanded(table)
    require(all(n<0 and held_value(ordered,p)==n for *p,n in held),'Exact held witness mismatch')
    out.mkdir()
    logs=out/'logs'
    logs.mkdir()
    if options.mode=='full':
        table=regenerate(out,logs,table)
    tensor_checks(out,logs,table,frozen)
    require(check_manifest()==entries,'Candidate changed while checking')
    summary={'mode':options.mode,'manifestEntries':entries,'rankGeneration':options.mode=='full',
             'controls':controls,'shiftedTensorEntries':count,'negativeEntries':count,
             'heldOffGrid':len(held),'referenceSHA256':digest(frozen),
             'maxChildRSSKiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
             'seconds':round(time.monotonic()-started,6)}
    (out/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
    print(json.dumps(summary,sort_keys=True))

if __name__=='__main__':
    main()
