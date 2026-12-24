"""Failure just below the certified range: for given n, the LARGEST alpha (steps 1e-8, searched downward from the certified lower end) at which
risk(threshold>=F(n,alpha), in 1e-6, rounded up)>alpha by A (mode L); then confirmed by B (progB lower bound). Threshold >F, so failure under both readings."""
import sys
if not __debug__: sys.exit("run without -O")
import subprocess
from ranges import Fup,Fr
from progB import riskB
from files import data,out,exe,num
def al_(k): return Fr(k,10**8)
for n,top in ((10772,444660),(11973,459630)):
    ks=list(range(top,top-200,-1)); ps=[-(-Fup(n,al_(k))//1000) for k in ks]; u=sorted(set(ps))
    o=subprocess.run([exe('dpA'),'4'],input=''.join('%d %d %d L\n'%(n,n%2,p) for p in u),capture_output=True,text=True,check=True).stdout.split('\n')
    r={int(l.split()[2]):num(l.split()[4]) for l in o if l}
    f=[(k,p) for k,p in zip(ks,ps) if Fr(r[p])>al_(k)]; assert f,(n,'no failure in the window'); k,p=f[0]
    lo,hi=riskB(n,n%2,p); assert Fr(lo)>al_(k) and k=={10772:444621,11973:459591}[n]
    print(n,'fails at alpha=%.8f'%float(al_(k)),'threshold %d/10^6, risk>=%.12f (A) %.12f (B)'%(p,r[p],lo),'; certified range starts at %.8f'%(top/1e8),flush=True)
for n,al in ((3000,Fr(1,500)),(10000,Fr(1,1000)),(1000,Fr(1,100000))):
    p=-(-Fup(n,al)//1000); lo,hi=riskB(n,n%2,p); assert Fr(lo)>al; print(n,float(al),'risk>=',lo,'(B)')
print('ALL OK')
