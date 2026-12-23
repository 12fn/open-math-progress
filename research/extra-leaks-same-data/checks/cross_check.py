"""Cross-check: ranks from compartment_leaks.py (determinants of the true coefficients, exact differences mod 2^31-1) against
check_ranks.py (traces and powers).  All output connectable models with n<=3, every leak set; samples with n=4,5."""
import sys, random, itertools, io, contextlib, os
here=os.path.dirname(os.path.abspath(__file__))
b={}; exec(open(here+'/compartment_leaks.py').read(),b)
cnt=0; rnd=random.Random(9)
for n in (2,3,4,5):
    sys.argv=['x',str(n),'random','0','1','mod']; g={}
    with contextlib.redirect_stdout(io.StringIO()): exec(open(here+'/check_ranks.py').read(),g)
    P=[(j,i) for j in range(n) for i in range(n) if i!=j]; subs=[c for r in range(n+1) for c in itertools.combinations(range(n),r)]
    it=[(  [P[k] for k in range(len(P)) if m>>k&1],In,L) for m in range(2**len(P)) for In in subs[1:] for L in subs] if n<=3 else \
       [(rnd.sample(P,rnd.randint(n-1,2*n)),rnd.choice(subs[1:]),rnd.choice(subs)) for _ in range(3000)]
    for E,In,L in it:
        if not b['outconn'](n,E) or not (E or L): continue
        x=b['dim'](n,E,In,L); y=g['rank'](E,In,(0,),L); cnt+=1
        if x!=y: x=max(x,b['dim'](n,E,In,L)); y=max(y,g['rank'](E,In,(0,),L))
        assert x==y,(n,E,In,L,x,y)
print("ranks agree on",cnt,"models")
