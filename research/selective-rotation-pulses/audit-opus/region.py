"""Where does the fastest constant attain the Theorem 2 minimum? (selective range 0<phi<L)
fixed area phi      : constant loses iff phi < P = pi(1-sqrt3 d)/sqrt(1+d^2) = 2 pi sin(pi/6-atan d)
matrix endpoint (2) : constant loses iff phi < min(P, 2pi-L)"""
from common import *
rng=np.random.default_rng(2); bad=0; nf=ne=0; top=(0,0)
for i in range(60000):
    d=np.exp(rng.uniform(np.log(.03),np.log(5))); L=L_(d); P=pi*(1-sqrt(3)*d)/sqrt(1+d*d); e=2*pi-L
    phi=rng.uniform(0,L); r=rng.random()
    if r<.3: phi=P*(1+rng.normal()*1e-3)
    elif r<.6: phi=min(e,P)*rng.uniform(0,1.1)
    if not 0<phi<L or min(abs(phi-P),abs(phi-e))<1e-7: continue
    c=min(tau(phi,d),tau(2*pi-phi,d) if 2*pi-phi<=L else 9e9); m=Fgate(phi,d)
    f1=F(phi,d)<tau(phi,d)-1e-10; f2=m<c-1e-10; ne+=f1; nf+=f2
    if f1!=(phi<P) or f2!=(phi<min(P,e)): bad+=1; print("mismatch",d,phi,f1,f2) if bad<10 else 0
    if f2 and abs(m-L-tau(L-phi,d))>1e-9: bad+=1; print("other winner",d,phi) if bad<10 else 0
    if f2: top=max(top,(phi,d))
print("fixed-area failures",ne,"matrix failures",nf,"mismatches",bad,"largest failing phi/pi, Delta",top[0]/pi,top[1])
d=sqrt(32)-3*sqrt(3); print("corner: Delta",d,"phi/pi",2*(1-1/sqrt(1+d*d)),"degrees",360*(1-1/sqrt(1+d*d)))
for d in (.18,.2,.21): print("Delta",d,"matrix range phi/pi <",min((1-sqrt(3)*d)/sqrt(1+d*d),2-L_(d)/pi),"fixed-area range <",(1-sqrt(3)*d)/sqrt(1+d*d))
for d in (.1,.2,.25,.3): print("phi=pi/2 Delta",d,": tau(phi)",tau(pi/2,d),"constant of area -3pi/2",tau(1.5*pi,d),"two-piece, area pi/2",F(pi/2,d),"gate minimum",Fgate(pi/2,d))
print("Fig 4a, phi=pi: max over Delta<sqrt3 of (constant - minimum)",max(tau(pi,d)-Fgate(pi,d) for d in np.linspace(.01,1.73,2000)))
print("Fig 4b, Delta=sqrt3: max over phi<pi",max(tau(p,sqrt(3))-Fgate(p,sqrt(3)) for p in np.linspace(.001,3.14,2000)))
print("Fig 4a beyond the cutoff, minimum T/pi at Delta/sqrt3=1.5, 2:",Fgate(pi,1.5*sqrt(3))/pi,Fgate(pi,2*sqrt(3))/pi)
