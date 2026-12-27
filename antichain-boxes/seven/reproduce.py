"""Rebuild the fixed-side-seven counter and verify the exact sign table."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent

def require(predicate,message):
    if not predicate:
        raise SystemExit(message)

def digest(data):
    return sha256(data).hexdigest()

def validate_count(data,pins):
    old=b''.join(line for line in data.splitlines(keepends=True)
                 if int(line.split()[0])<=12)
    require(digest(old)==pins['rank-counts.txt'],'changed degree-12 counts')
    require(digest(data)==pins['rank-counts-13.txt'],'changed degree-13 counts')

def validate_table(data,pins):
    table=json.loads(data)
    require(len(table)==43 and all(len(row)==43 and all(x<0 for x in row)
            for row in table),'invalid Newton signs')
    require(digest(data)==pins['newton-shift-1.json'],'changed Newton table')

def refusals(count,table,pins):
    lines=count.splitlines(keepends=True)
    fields=lines[-1].split()
    fields[-1]=str(int(fields[-1])+1).encode()
    damaged=b''.join(lines[:-1])+b' '.join(fields)+b'\n'
    changed=json.loads(table)
    changed[0][0]=1
    digest_only=json.loads(table)
    digest_only[0][0]-=1
    errors=[]
    for call in (lambda:validate_count(damaged,pins),
                 lambda:validate_table(json.dumps(changed).encode(),pins),
                 lambda:validate_table(json.dumps(digest_only).encode(),pins)):
        try:
            call()
        except SystemExit as exc:
            errors.append(str(exc))
    require(errors==['changed degree-13 counts','invalid Newton signs','changed Newton table'],'mutation accepted')
    return errors

def main():
    require(__debug__,'run without optimisation')
    require(sys.version_info[:3]==(3,12,14),'use Python 3.12.14')
    version=subprocess.check_output(['g++','-dumpfullversion'],text=True).strip()
    require(version=='14.2.0','use GNU C++ 14.2.0')
    subprocess.run(['sha256sum','--strict','-c','SOURCE.SHA256SUMS'],cwd=ROOT,check=True)
    pins=json.loads((ROOT/'EXPECTED.json').read_text())
    with tempfile.TemporaryDirectory(prefix='fixed-seven-') as temp:
        root=Path(temp)
        run=lambda argv,**kw:subprocess.run(argv,cwd=root,check=True,**kw)
        run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(ROOT/'stream.cc'),'-o','counts'])
        refusal=subprocess.run(['./counts','1','2'],cwd=root,capture_output=True)
        require(refusal.returncode==2 and refusal.stderr==b'unsupported rank budget\n'
                and not refusal.stdout,'invalid streamed degree accepted')
        for layers in ('1','2'):
            with (root/f'degree9-{layers}.txt').open('wb') as f:
                run(['./counts','9',layers],stdout=f)
        require((root/'degree9-1.txt').read_bytes()==(root/'degree9-2.txt').read_bytes(),
                'independent streamed layers disagree')
        with (root/'rank-counts-13.txt').open('wb') as f:
            run(['./counts','13','2'],stdout=f)
        count=(root/'rank-counts-13.txt').read_bytes()
        validate_count(count,pins)
        check=b''.join(line for line in count.splitlines(keepends=True) if int(line.split()[0])<=9)
        require(check==(root/'degree9-2.txt').read_bytes(),'degree-nine bound control differs')
        (root/'logs').mkdir()
        with (root/'logs/signs.stdout').open('wb') as f:
            run([sys.executable,'-B',str(ROOT/'signs.py')],stdout=f)
        table=(root/'newton-shift-1.json').read_bytes()
        validate_table(table,pins)
        result=subprocess.check_output([sys.executable,'-B',str(ROOT/'verify-table.py')],cwd=root)
        print(result.decode().strip())
        print(json.dumps({'comparisons':refusals(count,table,pins),
                'degreeNineLayersMatch':True,'sevenIndependentOrderIdealSlices':True,'fixedCube777':True,
                'newtonSHA256':digest(table),'rankCountSHA256':digest(count)},sort_keys=True))

if __name__=='__main__':
    main()
