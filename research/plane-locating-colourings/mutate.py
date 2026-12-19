#!/usr/bin/env python3
"""Negative tests. Input files are never edited. Use a fresh process for file tests."""
import json, subprocess, sys, tempfile
from pathlib import Path
import check

def rejects(cmd, match, data=None):
    run=subprocess.run(cmd,input=data,capture_output=True,text=True)
    if run.returncode!=1 or match not in run.stderr:
        raise RuntimeError((cmd,run.returncode,run.stdout,run.stderr))
    print('rejected',match)

def main():
    with tempfile.TemporaryDirectory(dir='.') as d:
        bad=Path(d)/'bad.txt'
        def vector(q,k,f,c):
            n=q*q+q+1
            bad.write_text(f'{q} {k} {f}\n'+' '.join(map(str,c[:n]))+'\n'+' '.join(map(str,c[n:]))+'\n')
            return [sys.executable,'check.py',str(bad)]
        q,k,f,c=check.read('certificates/7.txt')
        # First point lies on the zero horizontal line.
        c[0]=c[q*q+q+1]
        rejects(vector(q,k,f,c),'improper')
        # A proper but non-separating certificate obtained by one edit.
        q,k,f,c=check.read('certificates/7.txt')
        g=check.incidence(q,f)
        for v in range(len(c)):
            for x in range(k):
                alt=c.copy()
                alt[v]=x
                try: check.verify(k,g,alt)
                except ValueError as e:
                    if 'signature collision' in str(e):
                        rejects(vector(q,k,f,alt),'signature collision')
                        break
            else:continue
            break
        else:raise RuntimeError('no collision mutation')
        q,k,f,c=check.read('certificates/8.txt')
        rejects(vector(q,k,1,c),'non-field')
        table=json.loads(Path('certificates/small.json').read_text())
        table['7']['mixed_min']+=1
        bad.write_text(json.dumps(table))
        rejects([sys.executable,'small.py',str(bad)],'table mismatch at 7')
        # Alter one nonzero weight, preserving monotonicity and length.
        row=Path('certificates/rank.txt').read_text().splitlines()[0].split()
        row[5]='0'
        rejects(['./rank'],'invalid certificate',' '.join(row)+'\n')

if __name__=='__main__':main()
