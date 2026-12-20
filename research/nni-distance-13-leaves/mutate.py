"""Negative tests. Use --full to mutate the caterpillar array itself."""
import mmap
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import shutil
import sys

def rejects(command,expected):
    p=run(command,capture_output=True,text=True)
    if p.returncode!=1 or 'REJECT:' not in p.stderr or expected not in p.stderr:
        raise RuntimeError((command,p.returncode,p.stdout,p.stderr))
    print('Expected rejection:',p.stderr.strip(),flush=True)

with TemporaryDirectory(dir='.') as folder:
    d=Path(folder).relative_to(Path.cwd()) if Path(folder).is_absolute() else Path(folder)
    summary='cert/66.txt' if '--full' in sys.argv else 'cert/1.txt'
    raw=d/'candidate'
    run(['./search',Path(summary).read_text().split()[0],raw],check=True,capture_output=True)
    verify=['./verify',summary,raw]
    run(verify,check=True)
    # Swap two very different labels. The census and endpoints survive.
    with raw.open('r+b') as file, mmap.mmap(file.fileno(),0) as m:
        a,b=m.find(bytes([3])),m.find(bytes([21]))
        if min(a,b)<0:
            raise ValueError('test labels missing')
        m[a],m[b]=m[b],m[a]
    rejects(verify,'edge difference')
    # A false certificate which passes the edge inequalities. Every vertex
    # except the source is placed at distance one. Adapt the census too.
    with raw.open('r+b') as file, mmap.mmap(file.fileno(),0) as m:
        root=m.find(bytes([1]))
        if root<0:
            raise ValueError('source missing')
        for start in range(0,len(m),2**20):
            m[start:start+2**20]=bytes([2])*min(2**20,len(m)-start)
        m[root]=1
        src,end=Path(summary).read_text().split()[:2]
        (d/'flat').write_text(f'{src}\n{end}\n1\n1 {len(m)-1}\n')
    rejects(['./verify',d/'flat',raw],'no descending edge')
    for row,file in [('1','pair'),('64','second'),('66','diameter')]:
        path=f'cert/{file}.path'
        proof=f'cert/{row}.txt'
        run(['python3','check.py',proof,path],check=True)
        rows=Path(path).read_text().splitlines()
        rows[5]=rows[4]
        (d/'bad.path').write_text('\n'.join(rows)+'\n')
        rejects(['python3','check.py',proof,d/'bad.path'],'NNI failed')
    rejects(['python3','check.py','--reverse','cert/reverse.txt',d/'bad.path'],'NNI failed')
    for i in (1,2):
        shutil.copyfile(summary,d/f'{i}.txt')
    rejects(['python3','check.py',d],'repeated or unknown shape')
    values=Path(summary).read_text().split()
    values[-1]=str(int(values[-1])+1)
    (d/'1.txt').write_text(' '.join(values))
    rejects(['python3','check.py',d],'wrong orbit count')
    run(['python3','-B','classify.py','cert','cert/orbit.txt'],check=True)
    claims=Path('cert/orbit.txt').read_text().split()
    claims[-1]=str(int(claims[-1])-1)
    (d/'wrong-count').write_text(' '.join(claims))
    rejects(['python3','-B','classify.py','cert',d/'wrong-count'],'orbit sizes')
