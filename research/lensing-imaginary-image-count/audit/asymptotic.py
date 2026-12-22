"""tests at genuinely asymptotic beta: random aligned / tied / multiple-pole lenses. Eventual rule = rule at 1e24 and 1e30 (must agree);
contour count traced at increasing beta until it equals that, max 1e18; report the first beta decade of agreement and that it persists."""
import ref_trace; from ref_trace import *
mp.dps=90
import random,time
src=open('random_lenses.py').read().split('tot=bad=0')[0]; exec(src)
random.seed(777)
bad=0;n=0
for kind,N in [('al',6),('tie',6),('tie0',5),('mult',10)]:
    for q in range(N):
        L=rnd(kind)
        r1,r2=rule(L,mpf(10)**24)[0],rule(L,mpf(10)**30)[0]
        row=[count(L,mpf(10)**e)[0] for e in (3,6,10,16)]
        ok=(r1==r2==row[-1]); n+=1; bad+=not ok
        print(kind,q,'k=%s A=%s'%(mp.nstr(L.k,4),mp.nstr(L.A,2)),[(mp.nstr(p,4),len(c)) for p,c in L.lower],'poles',2*len(L.lower),'rule@1e24,1e30',r1,r2,'contours@1e3,1e6,1e10,1e16',row,'OK' if ok else 'MISMATCH',flush=True)
print('lenses',n,'mismatch',bad)
