"""Second coefficient set, far from the published one: check hypotheses, constants, direct shooting and full census count."""
from hp import *
import partB, subprocess, os
P=dict(B='1.9',rat='.26',A='205',s0='1.2',s2='.6',fi='.38',fl='.66',fs='.9',hl='0',hs='-7',half='.45')
mod=Mod(**P)
best=None
for Tp in range(-60,-8,4):
    for Q in range(280,380,10):
        try:
            z=newton(lambda z:(lambda o:[o[1]-mod.hl,o[2]])(ocean(mod,z[0],z[1],mod.c)),[mpf(Tp),mpf(Q)],it=12)
            r=ocean(mod,z[0],z[1],mod.c)[0]
            if r>mod.c and z[0]<mod.hs: best=z; break
        except Exception as e: pass
    if best: break
Tps,Qs=best; k=consts(mod,Tps,Qs)
print('Tp*,Q*,r*',*[mp.nstr(v,16) for v in (Tps,Qs,ocean(mod,Tps,Qs,mod.c)[0])]); print({a:mp.nstr(b,12) for a,b in k.items()})
S=lambda x:mod.s0-mod.s2*x*x
print('land signs at coast',mp.nstr(mod.fl*Qs*S(mod.c)-mod.A-mod.B*mod.hl,6),mp.nstr(mod.A+mod.B*mod.hl-mod.fi*Qs*S(mod.c),6))
partB.mod,partB.Tps,partB.Qs,partB.c=mod,Tps,Qs,mod.c
def ev2(m,s,zero=None):
    A=k['Ap'] if s>0 else k['Am']; c=mod.c
    if zero is None:
        F=lambda z:(lambda o,l:[l[0]-o[1],(l[1]-o[2])/m])(ocean(mod,z[1],Qs,c),land(mod,mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,m,Qs,c))
        return newton(F,[A,Tps])[0]
    n=zero; sg=s*(-1)**(n-1)
    F=lambda z:(lambda o,l:[l[2]-c,(l[4]-o[2])/m,o[1]-mod.hl])(ocean(mod,z[1],z[2],c),land(mod,mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,n,z[2],c))
    return newton(F,[A*(mpf(m)/(n-.5))**2,Tps,Qs-sg*k['R']/2/m])[2]
for m in (40,80):
    for s in (1,-1): print(m,s,'m^2 amp',mp.nstr(ev2(m,s),12),'m width',mp.nstr(m*abs(ev2(m,s,m)-ev2(m,s,m+1)),12))
a=[P[x] for x in ('B','rat','A','s0','s2','fi','fl','fs','hl','hs','half')]
for dq,al in ((0,0),(.3,0),(-.3,0),(0,.004)):
    out=subprocess.run(['./census2',repr(float(Qs+mpf(dq))),repr(float(Tps)),'100000','-1',str(al)]+a,env=dict(os.environ,DEC='4.5'),capture_output=True,text=True).stdout
    d=abs(dq)+abs(k['V'])*cos(mod.ang)*abs(al)
    print('dQ',dq,'al',al,'2R/delta',mp.nstr(2*k['R']/d,6) if d else 'inf','C/al',mp.nstr(k['C']/abs(al),5) if al else '',out.splitlines()[-2],out.splitlines()[-1][:700])
