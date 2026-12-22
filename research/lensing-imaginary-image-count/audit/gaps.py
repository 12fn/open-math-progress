"""Is 'large beta' reached? For each named lens: list every sign change (in beta) of Re v_i-Re v_j among lower
critical values on a fine log grid 1e-1..1e14, i.e. candidate Stokes crossings, plus caustic check (number of real saddles).
Then compare gap scaling with the series exponent at the top."""
from named_lenses import *
def lowers(L,b):
    S=L.saddles(mpf(b)); lo=[s for s in S if im(s)<-1e-30]; nr=sum(abs(im(s))<1e-30 for s in S)
    return lo+[max((s for s in S if abs(im(s))<1e-30),key=re)],nr   # include the far real saddle
def track(L,b0,b1,n):
    # follow lower saddles from b1 (large) downward by nearest matching
    out=[];prev,nr=lowers(L,b1); last=None; first_bad=None
    f=(mpf(b0)/b1)**(mpf(1)/n); b=mpf(b1); sg=None
    for k in range(n+1):
        lo,nr=lowers(L,b)
        if len(lo)!=len(prev) or nr!=1: out.append(('caustic/real-count change at beta~',mp.nstr(b,5)));break
        lo=[min(lo,key=lambda s:abs(s-p)) for p in prev]
        x=[re(L.g(s,b))*b for s in lo]
        cur=[x[i]>x[j] for i in range(len(x)) for j in range(i)]
        if sg is not None and cur!=sg: out.append(('Re v order change at beta~',mp.nstr(b,5)));break
        sg=cur;prev=lo;b*=f
    return out
if __name__=='__main__':
    for L,e in T:
        r=track(L,0.3,1e12,250)
        gaps=[]
        for b in (1e8,1e12):  # below: lower saddles only
            lo=lowers(L,b)[0][:-1];x=[re(L.g(s,mpf(b))) for s in lo]
            # smallest gap within same vertical line
            gaps.append(min(abs(x[i]-x[j]) for i in range(len(x)) for j in range(i)))
        ex=mp.log(gaps[1]/gaps[0])/mp.log(mpf(10)**-4)
        print(L.name,'| last event going down from 1e12:',r,'| min gap@1e12',mp.nstr(gaps[1],4),'exponent in eps',mp.nstr(ex,5),flush=True)
