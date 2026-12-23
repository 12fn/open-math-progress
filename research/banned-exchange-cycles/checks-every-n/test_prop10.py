# star world test: v=0; C1: 0 y T x ; C2: 0 x T' z ; no legal 0->y..z->0 in C1uC2; p with all swaps, no legal cycle p+arc of G. contradiction expected
import sys,random,time
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from ri import RI
from loc import st
def cfg(C,D,usep=True):
    m=max(C+D)+1; p=m; arcs={(c[i-1],c[i]) for c in (C,D) for i in range(len(c))}
    y,x,z=C[1],C[-1],D[-1]
    A=set(arcs)
    if usep: A|={(p,i) for i in range(m)}|{(i,p) for i in range(m)}
    f=RI(m+(1 if usep else 0),A); f.add([f.L(*C)]); f.add([f.L(*D)])
    for i in range(len(f.cy)):
        c=f.cy[i]; N=f.nx[i]
        if usep and p in f.sets[i]: f.add([(i+1) if len(c)==2 else -(i+1)])
        elif 0 in f.sets[i] and N[0]==y and N.get(z)==0: f.add([-(i+1)])
        elif len(c)==2: f.add([-(i+1)])
    return f.ok()
if __name__=="__main__":
    random.seed(int(sys.argv[1])); T=time.time(); lim=float(sys.argv[2]); N=int(sys.argv[3]); bad=0; seen=set(); np=0
    while time.time()-T<lim:
        m=random.randint(2,N); pool=list(range(2,2+m))   # x=1
        s1=random.sample(pool,random.randint(1,m)); s2=random.sample(pool,random.randint(1,m))
        if set(s1)|set(s2)!=set(pool): continue
        C=(0,*s1,1); D=(0,1,*s2)
        if (C,D) in seen: continue
        seen.add((C,D)); r=cfg(C,D)
        if r is not None: bad+=1; print('CONSISTENT',st([C]),st([D]),st(r),flush=True)
    print('tot',len(seen),'bad',bad); assert len(seen)>=100 and bad==0
