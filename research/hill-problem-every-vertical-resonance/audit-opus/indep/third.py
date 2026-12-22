from shoot import *
from dbl import line
import sys
from fractions import Fraction
R={'a':(0,-1,1,.38,.39),'b':(0,1,1,.42,.43),'c':(1,1,0,.32,.34),'d':(1,1,0,1.0579,1.0584),'e':(0,1,1,1.0627,1.0632),'f':(1,-1,1,1.0675,1.068)}
# driver idx, h0, m : 3*rot_driver - h0*rot_other = m
def main(key,qmax=60,shootit=True):
    dr,h0,m,a,b=R[key]
    f=lambda e:(lambda r:3*r[dr]-h0*r[1-dr]-m)([np.arccos(x[0])/(2*pi) for x in modes(e)])
    a,b=L(a),L(b);fa,fb=f(a),f(b);assert fa*fb<0
    for _ in range(9):
        c=b-fb*(b-a)/(fb-fa);fc=f(c)
        a,fa,b,fb=b,fb,c,fc
        if abs(b-a)<1e-20:break
    e=b;md=modes(e);M=FM(e)[1];rt=[float(np.arccos(x[0])/(2*pi)) for x in md]
    A,B,C=ABC(e,M,md);D=weights(e,md)
    x,y=md[dr][1:3];z,w=md[1-dr][1:3]
    if dr==1:A,C=C,A
    D1,D2=D[dr],D[1-dr]
    n=20;F=lambda s:sum(Vq(e,M,(x*np.cos(t)+y*np.sin(t))+s*(z*np.cos(3*h0*t)+w*np.sin(3*h0*t))) for t in [2*pi*j/n for j in range(n)])/n
    E=(F(1)-F(-1))/2; chk=(F(1)+F(-1))/2-(A+B+C)
    co=[float(v) for v in (2*D2*B-4*D1*C,3*D2*E,4*D2*A-2*D1*B,-D1*E)]
    roots=[r.real for r in np.roots(co) if abs(r.imag)<1e-9]
    print('REL',key,'driver',dr,'e',float(e),'h',float(h_of_e(e)),'rots',rt,'A,B,C,E',*[float(v) for v in(A,B,C,E)],'even check',float(chk),'cubic',co,'roots',roots,flush=True)
    if not shootit:return
    u=rt[dr];best=min((abs(p/q-u)*q**.5,p,q) for q in range(13,qmax) for p in range(1,q//2+1) if np.gcd(p,q)==1)
    _,p,q=best;es=find_e(dr,L(p)/q,e-L('.004') if e<1 else e-L('.0006'),e+L('.004') if e<1 else e+L('.0006'))
    md=modes(es);print(' p/q',p,q,'es-e',float(es-e),'q*comp',float(q*np.arccos(md[1-dr][0])/2/pi))
    for ent in rows(q):
        l1=line(es,dr,ent[0]);l2=line(es,1-dr,ent[0]);i,j=fix[ent[0]]
        for k0 in roots:
            # orient: phase of companion h0*3t vs base phase
            if ent[0]==('P',1):sg=1
            elif ent[0]==('P',3):sg=-h0
            else:
                t1=-np.arccos(md[dr][0])/2;t2=-np.arccos(md[1-dr][0])/2
                if ent[0][1]==3:t1+=pi/2;t2+=pi/2
                sg=int(np.sign(np.cos(3*h0*t1-t2)))
            am=L(sys.argv[2]) if len(sys.argv)>2 else L('.01')
            X=am*(l1+sg*L(k0)*l2);s=X[i];k=X[j]/X[i]
            tt=(4*A+3*E*k0+2*B*k0*k0)/D1
            try:k,ee,r=shoot(q,ent,s,es+am*am*tt,k)
            except Exception as ex:print('   fail',ent,k0,repr(ex));continue
            N=np.array([[l1[i],l2[i]],[l1[j],l2[j]]]);c=solve(N,np.array([s,s*k]))
            ck=symmetry_checks(ee,k,s,ent,q)
            print('  ',ent,'root',round(k0,5),'-> k',float(sg*c[1]/c[0]),'t pred',float(tt),'t',float((ee-es)/c[0]**2),'res',r,{a:ck[a] for a in('T_over_q','closure','earlier','frac','sym','rmin')},'vel',ck['start'][1],ck['end'][1],flush=True)
main(sys.argv[1])
