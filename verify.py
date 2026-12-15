"""Run from the unpacked project with Python 3.10+ and the pinned Lean toolchain."""
from pathlib import Path
import csv, re, subprocess, tempfile
import os
if not __debug__: raise SystemExit("Run without -O so all checks execute")
root = Path(__file__).resolve().parent
def run(*args):
    print('$', *args, flush=True)
    p = subprocess.run(args,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout,flush=True)
    p.check_returncode()
    if 'warning:' in p.stdout:
        raise SystemExit('unexpected warning')
    return p.stdout

files = sorted((root/'Mechanicus').glob('*.lean'))
imports = set((root/'Mechanicus.lean').read_text().splitlines())
assert imports == {'import Mechanicus.'+f.stem for f in files}
names = {}
for file in files:
    src = file.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide)\b', src), file
    ns = []
    for line in src.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end '):
            ns.pop()
        if line.startswith('theorem '):
            name = line.split()[1]
            names[file.stem,name]='.'.join(ns+[name])
rows = list(csv.DictReader((root/'Index.tsv').open(),delimiter='\t'))
assert len(rows) == len({r['TLP'] for r in rows}) == 526
linked = [r for r in rows if r['theorem']]
for r in linked:
    assert (r['companion_module'],r['theorem']) in names
run('lean','--version')
run('lake','build')
run('lake','env','lean','Examples.lean')
with tempfile.TemporaryDirectory() as d:
    audit = Path(d)/'Audit.lean'
    audit.write_text('import Mechanicus\n'+''.join('#print axioms '+n+'\n' for n in names.values()))
    log = run('lake','env','lean',str(audit))
    assert all("'"+n+"'" in log for n in names.values())
    assert 'sorryAx' not in log
    for ax in re.findall(r'axioms: \[([^\]]*)\]',log):
        assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, ax
os.environ['LEAN_NUM_THREADS'] = '1'
replay = run('lake','env','leanchecker','-v','Mechanicus')
assert all('replaying Mechanicus.'+f.stem in replay for f in files)
print(f'PASS | {len(files)} modules | {len(names)} theorems | {len(linked)} passage links | {len(rows)} rows')
