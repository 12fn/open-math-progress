"""Their fpt.rows(force=True) (no shortcuts) against indep.table. Reports recurrence usage."""
import sys,time
sys.dont_write_bytecode=True
sys.path.insert(0,'..')
from fpt import rows
from base.distances import moments
import indep
def go(n,k,W,center=None,force=True):
    st={}; t=time.time()
    a=rows(n,k,W,force=force,center=center,stats=st if force else None)
    t1=time.time()-t
    b=indep.table(n,k)[1:]
    print(n,k,'center',center,'force',force,'OK' if a==b else 'MISMATCH',st,f'{t1:.1f}s {time.time()-t-t1:.1f}s',flush=True)
    return a==b
bad=0
mode=sys.argv[1]
if mode=='small':
    for n in range(1,13):
        W=moments(n)
        for k in range(2,7): bad+=not go(n,k,W)
        for k in (7,8,9,12): bad+=not go(n,k,W,force=False)
else:
    for s in sys.argv[2:]:
        n,k,*c=s.split(',')
        n,k=int(n),int(k); bad+=not go(n,k,moments(n),center=tuple(map(int,c)) if c else None)
print('BAD',bad)
