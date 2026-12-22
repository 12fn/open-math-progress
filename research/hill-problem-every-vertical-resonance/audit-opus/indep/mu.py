from shoot import *
from dbl import line
import sys
# near-resonance reduced model for relation b at 5/14 vs shooting
A,B,C,E=-9.755694462272618,2.3471554574883005,0.9418903352564908,-1.6447519515084248
es=find_e(0,L(5)/14,.418,.426);md=modes(es);D1,D2=[float(v) for v in weights(es,md)]
A,B,C=[float(v) for v in ABC(es,None,md)]
O2=float(Om(md[1][1],md[1][2]));dth=float(np.arccos(md[1][0])-2*pi/14)
for s in (.003,.01,.02,.03,.05):
    # linear term for comp: Om*sin(d(th2-th2res))/d
    mu=O2*np.sin(7*dth)/7/s**2
    # k(D2 t+mu)-E-2Bk-4Ck^3=0, t=(4A+3Ek+2Bk^2)/D1
    co=[2*D2*B-4*D1*C,3*D2*E,4*D2*A-2*D1*B+D1*mu,-D1*E]
    rt=sorted(r.real for r in np.roots(co) if abs(r.imag)<1e-9);print('s',s,'mu',mu,'model k',rt,flush=True)
    for ent in rows(14):
        l1=line(es,0,ent[0]);l2=line(es,1,ent[0]);i,j=fix[ent[0]];sg=1 if ent[0][1]==1 else -1
        for k0 in rt:
            am=L(s);X=am*(l1+sg*L(k0)*l2);sc=X[i];k=X[j]/X[i];tt=(4*A+3*E*k0+2*B*k0*k0)/D1
            try:k,ee,r=shoot(14,ent,sc,es+am*am*tt,k)
            except Exception as ex:print('   fail',ex);continue
            N=np.array([[l1[i],l2[i]],[l1[j],l2[j]]]);c=solve(N,np.array([sc,sc*k]))
            print('   ',ent,'seed',round(k0,4),'k',float(sg*c[1]/c[0]),'t',float((ee-es)/c[0]**2),'amp',float(c[0]),'r',r,flush=True)
