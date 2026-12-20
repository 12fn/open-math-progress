#!/usr/bin/env python3
"""Sweep pairs.py: for each n try k=LB(n) with a 0 required, then k=LB(n)+1. usage: sweep.py lo hi out jobs tl W"""
import sys,subprocess,os
from concurrent.futures import ThreadPoolExecutor
lo,hi,out,jobs,tl,W=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),sys.argv[5],sys.argv[6]
D=int(sys.argv[7]) if len(sys.argv)>7 else None
here=os.path.dirname(os.path.abspath(__file__))
def LB(n):
    g=0
    while (g+1)**2+6*(n+1)*(g+1)+2<=3*n*n: g+=1
    return n-g
def one(n):
    for k in ((LB(n)+D,) if D is not None else (LB(n),LB(n)+1)):
        r=subprocess.run([sys.executable,'-I',here+'/pairs.py',str(n),str(k),W,'1',tl,'1'],capture_output=True,text=True)
        line=(r.stdout or r.stderr[-200:]).strip()
        with open(out,'a') as f: f.write(line+'\n')
        if 'FOUND' in line: return
with ThreadPoolExecutor(jobs) as ex: list(ex.map(one,range(lo,hi+1)))
