"""Claim one of the completed split files and check disjoint batches of lines."""
from batch import build
from hashlib import sha256
from pathlib import Path
import sys, subprocess, time, json, lzma, resource, os
from itertools import islice
from concurrent.futures import ThreadPoolExecutor

BATCH=1024
out=Path("proofs")
def digest(b):return sha256(b).hexdigest()
def sizes():
    table={}
    for line in Path("split.log").read_text().splitlines():
        if line.startswith('done '):
            fields=line.split()
            table[int(fields[1])]=int(fields[6])
    return table
def invoke(command,code,msg):
    start=time.monotonic()
    run=subprocess.run(command,capture_output=True)
    elapsed=time.monotonic()-start
    log=run.stdout.decode().replace('\r','')
    err=run.stderr.decode().replace('\r','')
    if run.returncode!=code or msg not in log.splitlines():
        raise RuntimeError((command,run.returncode,log[-4000:],err[-4000:]))
    return dict(command=command,exit=run.returncode,stdout=log,stderr=err,seconds=elapsed)
def certify(item):
    job,start,lines=item
    tag=f'{job:02d}-{start:07d}'
    prefix=out/tag
    cnf=prefix.with_suffix('.cnf')
    drat=prefix.with_suffix('.drat')
    record=dict(job=job,begin=start,end=start+len(lines),input=digest(''.join(lines).encode()))
    formula=build(lines).encode()
    cnf.write_bytes(formula)
    record['cnf']=digest(formula)
    record['solve']=invoke(['./cadical','--plain','--no-lucky','--no-walk','-q',str(cnf),str(drat)],20,'s UNSATISFIABLE')
    record['check']=invoke(['./drat-trim',str(cnf),str(drat),'-i','-U'],0,'s VERIFIED')
    proof=drat.read_bytes()
    assert proof and proof.endswith(b'a\0')
    record['drat']=digest(proof)
    record['bytes']=len(proof)
    prefix.with_suffix('.drat.xz').write_bytes(lzma.compress(proof,preset=2))
    prefix.with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n')
    cnf.unlink()
    drat.unlink()
    return tag,len(lines),record['solve']['seconds'],record['check']['seconds']
def tasks(lo,hi):
    for i in reversed(range(lo,hi)):
        while i not in sizes():
            if 'TOTAL' in Path('split.log').read_text():raise RuntimeError('job absent')
            time.sleep(3)
        expected=sizes()[i]
        with open(f'cubes/{i}.txt') as f:
            for start in range(0,expected,BATCH):
                lines=list(islice(f,BATCH))
                assert len(lines)==min(expected-start,BATCH)
                yield i,start,lines
            assert not f.read()
if __name__=='__main__':
    lo,hi,n=map(int,sys.argv[1:])
    resource.setrlimit(resource.RLIMIT_AS,(1400*1024**2,)*2)
    out.mkdir(exist_ok=True)
    start=time.monotonic()
    print('jobs',lo,hi,'workers',n,'started',time.time(),flush=True)
    # Keep at most n queued batches.
    with ThreadPoolExecutor(max_workers=n) as pool:
        pending=[]
        for item in tasks(lo,hi):
            pending.append(pool.submit(certify,item))
            if len(pending)>=n:print(*pending.pop(0).result(),flush=True)
        for work in pending:print(*work.result(),flush=True)
    print('done',time.monotonic()-start,flush=True)
