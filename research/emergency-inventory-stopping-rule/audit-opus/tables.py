"""S1<=130, S2<=160. Recompute the paper's zero-lead-time parameter grid (Tables 5-8) with enum.cpp and look for false stops.
usage: tables.py ENUM_BINARY MODE [paper_text_tables.json]"""
import subprocess,sys,json
from concurrent.futures import ThreadPoolExecutor
E,mode=sys.argv[1:3]
NU=[10,1,.5,.25,.1]; R=[1,.8,.5,.25,.1,.05,.01]
jobs=[(b,Ko,rat,l,r) for b,Ko in [(10,10),(10,100),(100,10),(100,100)] for rat in (3,5) for l in NU for r in R]
def run(j):
    b,Ko,rat,l,r=j; nu=1/l; mu=r*nu
    L=160; S=130
    o=subprocess.run([E]+[repr(float(x)) for x in (5,mu,nu,1,b,Ko,rat*Ko,5,5)]+[str(L),str(S),mode],capture_output=True,text=True).stdout.split('\n')
    return [ (int(q[0]),float(q[1]),*map(int,q[2:])) for q in (x.split() for x in o if x)]
with ThreadPoolExecutor(10) as ex: res=list(ex.map(run,jobs))
out=[]
for j,F in zip(jobs,res):
    st=next(k for k in range(len(F)-1) if F[k+1][1]-F[k][1]>=0)
    g=min(F,key=lambda q:q[1])
    fs=F[st]; loss=(fs[1]/g[1]-1)*100
    out.append((j,fs,g,loss,max(F[k][1] for k in range(st,F.index(g)+1))))
    print(*j,'stop',fs[0],f'{fs[1]:.4f}',fs[2:],'global',g[0],f'{g[1]:.4f}',g[2:], '' if loss<1e-9 else f'FALSE STOP loss {loss:.4f}%')
