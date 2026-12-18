# SEARCH DRIVER (untrusted): blanket CP-SAT search for Z(m,l,c) over a range, skipping instances that fail a counting test.
import sys, os, time, zs
def countable(m,l,c):
    n=2**(m+1)-1+l
    items=[(c-i,1) for i in range(1,l+1)]+[(c+d,2**d) for d in range(m+1)]
    reach={0}
    for s,k in items:
        new=set(reach)
        for j in range(1,k+1):
            if j*s>n: break
            new|={r+j*s for r in reach if r+j*s<=n}
        reach=new
    return n in reach
if __name__=="__main__":
    tl=float(sys.argv[1]); m=int(sys.argv[2]); l0,l1,c0,c1=map(int,sys.argv[3:7])
    for c in range(c0,c1+1):
        for l in range(l0,l1+1):
            if c<l+1: continue
            if not countable(m,l,c): continue
            t0=time.time(); r=zs.attempt(m,l,c,tl)
            if 'cached' not in r: print(m,l,c,r,f"{time.time()-t0:.0f}s",flush=True)
