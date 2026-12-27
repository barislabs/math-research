"""Regenerate all exact antichain box checks from the shipped sources."""
if not __debug__:
    raise SystemExit('run without optimisation')
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent

SOURCES=frozenset(('README.md','PROOF.md','NOTICE-CXX.md','verify.py','cross.py',
    'axis/certificate.py','axis/colors.cc','axis/legacy.py','axis/signed-tail.py','axis/sharpen.py',
    'axis/adjugate.py','six/newton-six-packed.py','six/ranks.cc'))

def inputs():
    entries={}
    for line in (root/'SOURCE.SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        p=Path(name)
        assert not p.is_absolute() and '..' not in p.parts and name not in entries
        assert hashlib.sha256((root/p).read_bytes()).hexdigest()==digest,name
        entries[name]=digest
    assert set(entries)==SOURCES
    assert {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}==SOURCES|{"SOURCE.SHA256SUMS"}
    return entries


def run(args, cwd, stdout=None):
    subprocess.run(args,cwd=cwd,check=True,stdout=stdout)


def refuse(args,cwd,marker):
    result=subprocess.run(args,cwd=cwd,capture_output=True,text=True)
    assert result.returncode==1 and result.stdout=='' and marker in result.stderr,result


assert sys.version_info[:3]==(3,12,14),sys.version
with tempfile.TemporaryDirectory(prefix='six-and-tail-') as tmp:
    tmp=Path(tmp)
    before=inputs()
    for name in before:
        p=tmp/name
        p.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(root/name,p)
    axis=tmp/'axis'; six=tmp/'six'
    shutil.copyfile(axis/'legacy.py',six/'legacy.py')
    py=sys.executable
    run(['g++','--version'],tmp)
    run(['g++','-std=c++20','-O3','-Wall','-Wextra','colors.cc','-o','colors'],axis)
    with (axis/'types.txt').open('x') as out:
        run(['./colors'],axis,out)
    for source in ['certificate.py','signed-tail.py','sharpen.py','adjugate.py']:
        run([py,'-B',source],axis)
    run(['g++','-std=c++20','-O3','-Wall','-Wextra','ranks.cc','-o','ranks'],six)
    with (six/'rank-counts.txt').open('x') as out:
        run(['./ranks','14'],six,out)
    run([py,'-B','newton-six-packed.py'],six)
    run([py,'-B','cross.py'],tmp)
    for cwd,name in [(axis,'certificate.py'),(axis,'signed-tail.py'),(axis,'sharpen.py'),(axis,'adjugate.py'),(six,'newton-six-packed.py'),(tmp,'cross.py')]:
        refuse([py,'-B','-O',name],cwd,'run without optimisation')
    broken=tmp/'mutation'
    broken.mkdir()
    for name in ('types.txt','axis-grid-2.json','signed-tail.py','legacy.py','sharpen.py'):
        shutil.copyfile(axis/name,broken/name)
    grid=broken/'axis-grid-2.json'
    values=json.loads(grid.read_bytes())
    values[0]-=1
    grid.write_text(json.dumps(values,separators=(',',':'))+'\n')
    for name in ['signed-tail.py','sharpen.py']:
        refuse([py,'-B',name],broken,'assert sha256(')
    for label,source,counts,script,marker in (
      ('axis-count',axis,'types.txt','certificate.py','assert [count(a,k)'),
      ('six-count',six,'rank-counts.txt','newton-six-packed.py','packed counting recurrence differs')):
        altered=tmp/label
        altered.mkdir()
        for name in (script,'legacy.py'):
            shutil.copyfile(source/name,altered/name)
        lines=(source/counts).read_text().splitlines()
        fields=lines[1].split()
        fields[-1]=str(int(fields[-1])+1)
        lines[1]=' '.join(fields)
        (altered/counts).write_text('\n'.join(lines)+'\n')
        refuse([py,'-B',script],altered,marker)
    assert inputs()==before
print('All exact signs, finite bounds, independent counts and refusal controls passed.')
