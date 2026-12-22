"""Exercise the standalone checker with actual files, including late corruptions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys

base = json.loads(Path('cert/small.json').read_text())
with TemporaryDirectory(dir='.') as tmp:
    path = Path(tmp)/'input.json'
    def run():
        path.write_text(json.dumps(base))
        return subprocess.run([sys.executable,'check.py',str(path)],capture_output=True,text=True)
    run().check_returncode()
    for i,row in enumerate(base,1):
        for key in ('P','Q'):
            row[key][-1]+=1
            test = run()
            row[key][-1]-=1
            if test.returncode!=1 or 'ValueError: coefficient mismatch' not in test.stderr:
                raise RuntimeError((i,key,test.stdout,test.stderr))
            print(i,key,test.stderr.splitlines()[-1])
    desc = json.loads(Path('cert/resultant.json').read_text())
    def dettest():
        path.write_text(json.dumps(desc))
        return subprocess.run([sys.executable,'identity.py',str(path)],capture_output=True,text=True)
    dettest().check_returncode()
    desc['factors'][-1][0][2]+=1
    test = dettest()
    if test.returncode!=1 or 'ValueError: resultant mismatch' not in test.stderr:
        raise RuntimeError(test.stderr)
    print(test.stderr.splitlines()[-1])
    path.write_text('[55]')
    test = subprocess.run([sys.executable,'mod3.py',str(path)],capture_output=True,text=True)
    if test.returncode!=1 or 'ValueError: modular class mismatch' not in test.stderr:
        raise RuntimeError(test.stderr)
    print(test.stderr.splitlines()[-1])
    # Test the data comparisons independently of polynomial corruption.
    snapshot = Path(tmp)/'sources'
    snapshot.mkdir()
    for src in Path('sources').glob('*.txt'):
        if src.name.startswith(('b23188','table15')):
            (snapshot/src.name).write_bytes(src.read_bytes())
    for name in ['table15.txt','b231886.txt','b231887.txt','b231888.txt']:
        source=snapshot/name
        saved=source.read_text()
        body,last=saved.rsplit(None,1)
        source.write_text(body+' '+str(int(last)+1)+'\n')
        test=subprocess.run([sys.executable,str(Path('check.py').resolve()),
                             str(Path('cert/small.json').resolve())],
                            cwd=tmp,capture_output=True,text=True)
        source.write_text(saved)
        reason = 'Table 15' if name=='table15.txt' else 'OEIS'
        if test.returncode!=1 or 'ValueError: '+reason not in test.stderr:
            raise RuntimeError((name,test.stderr))
        print(name,test.stderr.splitlines()[-1])
