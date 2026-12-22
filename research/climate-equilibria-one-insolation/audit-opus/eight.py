"""How many distinct symmetric solutions at Q=288.5 sit on branches already in the authors' deposit? Polish each interpolated seed."""
import sys,os,numpy as np
from hp import *
d=sys.argv[1]; Q=float(sys.argv[2]); g=np.arange(0,np.pi,.01); out=[]
for f in sorted(os.listdir(d)):
    if not f.endswith('.txt') or 'asym' in f: continue
    v=np.array([float(s.strip().replace('*^','e')) for s in open(os.path.join(d,f)) if s.strip()]).reshape(-1,316)
    v=v[np.argsort(v[:,0])]
    if not v[0,0]<=Q<=v[-1,0]: continue
    T=np.array([np.interp(Q,v[:,0],v[:,k]) for k in range(1,316)])
    try:
        r=match(float(np.interp(np.pi/2,g,T)),float(T[0]),mpf(repr(Q)))
        c=(len(r[2][2]),len(r[3][2])); te,tp=float(r[0]),float(r[1]); ok=bool(signs(r[2],r[3]) and r[4]<mpf(10)**-20)
        new=all(abs(te-a)+abs(tp-b)>1e-4 for a,b in out)
        if ok and new: out.append((te,tp))
        print(f"{f[:-4]:48s} seed ({np.interp(np.pi/2,g,T):.4f},{T[0]:.4f}) -> ({te:.6f},{tp:.6f}) land/sea {c} converged+signs {ok} residual {mp.nstr(r[4],2)} exact-row {bool(np.any(v[:,0]==Q))} {'NEW' if new else 'repeat'}",flush=True)
    except Exception as e: print(f,str(e)[:80])
print('distinct deposited symmetric branches at Q',Q,':',len(out))
