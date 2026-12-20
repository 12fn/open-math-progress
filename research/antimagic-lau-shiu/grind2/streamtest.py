"""Compile and independently verify the Section 4 algorithm on explicit graphs.
Use --wide for the 94 and 269 million edge cases. No binary files are retained.
"""
from pathlib import Path
import argparse
import json
import os
import struct
import subprocess as sp
import sys
import tempfile

root=Path(__file__).resolve().parent

def mutation_tests(checker):
    # Cross-check the stream ordering with a previously verified small graph.
    from check import check
    with (root/'lab/grid.jsonl').open() as data:
        a,b,m,rows=json.loads(next(data))
    check(a,b,m,rows,3)
    seq=[a,b,m]+[r[k] for k in range(2*m+1) for r in rows]
    def run(z,result):
        data=struct.pack('<'+'I'*len(z),*z)
        p=sp.run([checker],input=data,capture_output=True)
        if p.returncode!=result:raise RuntimeError((p.returncode,p.stdout,p.stderr))
    run(seq,0)
    run(seq[:-1],1)
    run(seq+[1],1)
    z=seq.copy()
    z[3]=z[4]
    run(z,1)
    z=seq.copy()
    z[3],z[4]=z[4],z[3]
    run(z,1)
    print('The stream checker accepted a small witness and rejected four mutations.',flush=True)

def exercise(exe,checker,case):
    with sp.Popen([exe,*map(str,case)],stdout=sp.PIPE) as p:
        proof=sp.run([checker],stdin=p.stdout,capture_output=True,text=True)
        p.stdout.close()
        if p.wait() or proof.returncode:raise RuntimeError((case,proof.stderr))
        a,b,m=case
        if not proof.stdout.startswith(f'{a} {b} {m} verified {a*b*(2*m+1)} edges, sums '):
            raise RuntimeError(proof.stdout)
        print(proof.stdout.strip(),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wide',action='store_true')
    opt=parser.parse_args()
    if sys.byteorder!='little':parser.error('little-endian host required')
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        build=Path(tmp)
        for name in ['streamcheck','large']:
            sp.run(['g++','-std=c++17','-Wall','-Wextra','-O3',root/(name+'.cpp'),
                    '-o',build/name],env={**os.environ,'TMPDIR':tmp},check=True)
        mutation_tests(build/'streamcheck')
        cases=[(2,901,1203),(4,901,1201),(8,903,1203),(2,901,1803),(2,901,3599),(8,901,3603),(6,901,3603)]
        if opt.wide:cases+=[(6,1401,5603),(4,2901,11603),(4,2903,11611)]
        for t in cases:exercise(build/'large',build/'streamcheck',t)

if __name__=='__main__':main()
