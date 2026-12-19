from packtest import *
import verify
@lru_cache(None)
def file_pop(w,m,t):
    fn=Path(f'bank/{w}_{m}_{t}.gz')
    if fn.exists():
        counts=verify.check(verify.read(fn),w,m,t)
        return Counter({w-i:n for i,n in counts.items()})
def scale(pop,n):return Counter({a:n*v for a,v in pop.items()})
@lru_cache(None)
def zz(h,t,c):
    if h<7:return
    pp=file_pop(h+c,h,t)
    if pp:return pp
    for k,l in [(4,-1),(7,-2)]:
        for m in range(7,min(12,h)+1):
            pp=file_pop(h+c,m,l)
            if pp:
                sub=zz(h-k,t,c)
                if sub:return sub+scale(pp,1<<(h-m))
@lru_cache(None)
def upper(L,z):
    return zz(L-5,1+z,L+1)
@lru_cache(None)
def cap(L,z):
    w=2*L-4
    # B(w,2,lam)
    dd=cdict()
    if (w,2) not in dd:return
    lev,c=dd[w,2]
    if lev>L-5:return
    _,_,_,pop=verify.old.check_shave(c)
    return Counter({w-i:n*(1<<(L-5-lev)) for i,n in pop.items()})
@lru_cache(None)
def cdict():return verify.old.load_all(False)['shave']
if __name__=='__main__':
    for l in range(21,51):
        print(l,upper(l,-1),upper(l,1),cap(l,0))
