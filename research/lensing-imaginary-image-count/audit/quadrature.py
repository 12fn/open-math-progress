"""refined quadrature for the one entry of conflict.py whose residual was not small (beta=1 is 0.017 from the change at 0.98353)"""
import conflict; from conflict import *
for k,b,n in (('1','1.3',24),('1','1.3',100),('1','1',100),('1','1',400)):
    conflict.NP=n; L=Lens([quad(1,mpf(1))],k); b=mpf(b); S=L.saddles(b); I=direct(L,b)
    R=[s for s in S if abs(im(s))<1e-30]; C=sorted([s for s in S if abs(im(s))>1e-30 and im(L.g(s,b))<0],key=re)
    t=[J(L,b,S,s)[0] for s in R+C]
    f=lambda ix: mp.nstr(min(abs(I-sum(e*t[i] for e,i in zip(sg,ix))) for sg in product((1,-1),repeat=len(ix))),3)
    print('kappa',k,'beta',mp.nstr(b,3),'panels',n,'real',f([0]),'real+c0',f([0,1]),'real+c1',f([0,2]),'all',f([0,1,2]),flush=True)
