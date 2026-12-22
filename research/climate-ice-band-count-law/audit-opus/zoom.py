"""Zoomed census of all solutions with N>60 near Q*: window in left-pole temperature around the ocean with coast at threshold."""
import subprocess,os
from hp import *
mod=Mod(); Tps,Qs=qstar(mod,-39.0158,297.3912)
for dq,al in ((.1,0),(-.1,0),(.05,0),(-.05,0),(0,.0005),(0,.001),(.05,.0005)):
    Q=Qs+mpf(dq); b=sin(mod.ang-mpf(al))
    T=findroot(lambda t:ocean(mod,t,Q,b)[1]+1,(Tps,Tps+mpf('1e-4')))
    env=dict(os.environ,DEC='6',LO=str(float(T)-.06),HI=str(float(T)+.06))
    out=subprocess.run(['./census',repr(float(Q)),repr(float(T)),'400000','-1',str(al)],env=env,capture_output=True,text=True).stdout
    per={}
    for w in out.split('per-N(icy,warm): ')[1].split():
        n,r=w.split(':'); per[int(n)]=tuple(map(int,r.split(',')))
    lo=61; bad={n:v for n,v in per.items() if n>=lo and v!=(1,1)}
    d=abs(dq)+113.6426112*cos(pi/8)*abs(al); full=sum(sum(v) for n,v in per.items() if n>=lo)+2*(lo-1)+14
    print('dQ',dq,'alpha',al,'max N',max(per),'R/delta %.2f'%(18.2193732/d),'total (with N<=60 at 2 each, 14 at N=0) ',full,'2R/delta %.2f'%(2*18.2193732/d),'exceptions',bad,flush=True)
