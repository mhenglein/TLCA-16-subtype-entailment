"""Replay the standalone proof against the adjacent project sources."""
from pathlib import Path
import hashlib, os, re, subprocess, time, tempfile
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
task = Path(__file__).resolve().parent
src = task.parent / "lean"
mod = entry = "Subtail.TerminalBudgetPilot"
pin = (src/'lean-toolchain').read_text().strip().split(':')[-1].lstrip('v')
env = dict(os.environ, LEAN_NUM_THREADS="1")
env.pop('LEAN_SYSROOT',None)
env.pop('LEAN_PATH',None)
def run(args,stdin=None):
    p = subprocess.run(args,cwd=src,env=env,input=stdin,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    if p.stdout: print(p.stdout.rstrip(),flush=True)
    if p.returncode: raise SystemExit(p.returncode)
    return p.stdout
version = run(['lean','--version'])
assert 'version '+pin+',' in version
seen=set()
t0=time.monotonic()
with tempfile.TemporaryDirectory(prefix='tlca-replay-') as directory:
    out = Path(directory)
    env['LEAN_PATH']=directory
    def visit(m):
        if m in seen: return
        rel = Path(m.replace('.','/')+'.lean')
        path = task / rel.name if m == entry else src / rel
        if not path.is_file():
            if m.split('.')[0] in {'Init','Lean','Std','Lake'}: return
            raise SystemExit("Missing source "+str(path))
        for d in re.findall(r'^(?:public +)?import +([A-Za-z_][A-Za-z0-9_.]*)',path.read_text(),re.M):
            visit(d)
        file=out/rel.with_suffix('.olean')
        file.parent.mkdir(parents=True,exist_ok=True)
        print("building",m,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
        if m == entry:
            local = out / rel
            local.write_bytes(path.read_bytes())
            run(['lean','-R',str(out),'-o',str(file),str(local)])
        else:
            run(['lean','-o',str(file),str(rel)])
        seen.add(m)
    visit(mod)
    print("compiled",len(seen),"modules",round(time.monotonic()-t0,2),"seconds",flush=True)
    run(['leanchecker','--fresh','-v',mod])
    audit=task/'Audit.lean'
    if mod == entry:
        assert audit.is_file()
        text=run(['lean','--stdin'],audit.read_text())
        assert 'sorryAx' not in text and 'depends on axioms' in text
        entries = re.findall(r'depends on axioms: \[([^\]]*)\]',text)
        assert len(entries) == int(re.search(r'Audited (\d+) declarations',text).group(1)) > 0
        for names in entries:
            assert {n.strip() for n in names.split(',') if n.strip()} <= {'propext','Quot.sound','Classical.choice'}, names
    print("PASS",mod,round(time.monotonic()-t0,2),"seconds")
