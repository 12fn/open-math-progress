"""Distribute the first four decisions across local worker processes."""
import sys, subprocess, itertools, concurrent.futures, pathlib
goal, jobs = sys.argv[1:]
prefix='.tmp/b'+goal+'-'
paths = [''.join(p) for p in itertools.product('10',repeat=4)]
def launch(path):
    a=prefix+path
    with open(a+'.log','w') as f:
        subprocess.run(['.tmp/prove',goal,a,'740','5',path],check=True,stderr=f)
    print(path,'finished',flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=int(jobs)) as pool:
    list(pool.map(launch,paths))
def combine(p):
    if len(p)==4:
        return pathlib.Path(prefix+p).read_text().splitlines(keepends=True)
    left,right=combine(p+'0'),combine(p+'1')
    n=len(p)+1
    if left[:n]!=right[:n] or not left[n-1].startswith('B '): raise ValueError('bad prefix')
    return left+right[n:]
pathlib.Path('.tmp/proof'+goal).write_text(''.join(combine('')))
