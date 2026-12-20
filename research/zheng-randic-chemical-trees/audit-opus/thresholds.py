# Opus audit: thresholds from brute-force profiles (double precision bisection).
import pickle
prof=pickle.load(open('profiles.pkl','rb'))
def H(P,n,t): return sum(c*(4.0/p)**t for p,c in P)-(n-3)-2*2.0**t
def bis(f,lo,hi,it=200):
    flo=f(lo)
    for _ in range(it):
        m=(lo+hi)/2
        if (f(m)>=0)==(flo>=0): lo=m
        else: hi=m
    return (lo+hi)/2
def first_root(P,n):
    t=0.0005
    if H(P,n,t)>=0: return 0.0
    while t<4:
        t2=t+0.005
        if H(P,n,t2)>=0: return bis(lambda s:H(P,n,s),t,t2)
        t=t2
    return None
r=bis(lambda t:4*2**t+4*(2/3)**t+2*(1/3)**t+0.25**t-11,0.7,0.85)
a=bis(lambda t:-(2**t+2*(2/3)**t+(1/3)**t-0.5**t-3),0.7,0.76)
print('r',r,'beta',-r,'alpha1',-a)
out=[]
for n in sorted(prof):
    best=None;arg=None
    for P in prof[n]:
        s=first_root(P,n)
        if s is not None and (best is None or s<best): best,arg=s,P
    print(n,'profiles',len(prof[n]),'s_n %.12f alpha~ %.12f'%(best,-best),'argmin',arg,flush=True)
