# exact rational risks: count paths directly (without replacement), independent of formula (1)
from fractions import Fraction as Fr; from math import comb
import subprocess,sys
def exact(n,A,p,q,strict=False):
    cur={0:1}; hit=0
    for t in range(1,n+1):
        nw={}
        for s,c in cur.items():
            for e in(1,-1):
                x=s+e; a=(t+x)//2
                if a>A or t-a>n-A: continue
                nw[x]=nw.get(x,0)+c
        cur={}
        for s,c in nw.items():
            l,r=s*s*q*q,p*p*t
            if s>0 and (l>r if strict else l>=r) or (s==0 and p==0 and not strict): hit+=c*comb(n-t,A-(t+s)//2)
            else: cur[s]=c
    return Fr(hit,comb(n,A))
if __name__=="__main__":
    bad=0
    for (p,q) in((100,100),(141,100),(1414,1000),(1415,1000),(1155,1000),(2,1),(2236,1000),(25,10),(3,1),(37,10)):
      for st in(0,1):
        ns=list(range(1,42))+[60,61,100,101,150,151,200,201]
        o=subprocess.run(['./myfp','risk',str(p),str(q),str(st)]+[str(n) for n in ns],capture_output=True,text=True); 
        if o.stderr: print(p,q,st,o.stderr[:80])
        for l in o.stdout.splitlines()[1:]:
            w=l.split(); n=int(w[0][2:]); r=float(w[1].split('=')[1]); e=float(exact(n,(n+1)//2,p,q,st)); m=[]
            if abs(r-e)>1e-11*max(e,1e-30): bad+=1; print('DIFF',p,q,st,n,r,e)
            if n%2:
                e=float(exact(n,n//2,p,q,st)); r=float(w[3])
                if abs(r-e)>1e-11*max(e,1e-30): bad+=1; print('DIFF-',p,q,st,n,r,e)
    print('bad',bad)
