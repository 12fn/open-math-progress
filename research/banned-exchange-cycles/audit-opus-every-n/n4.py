"""n=4: all 2^20 families up to relabelling. Survivors = no one-agent improvement (any size of move) lowers the worst core allotment,
decided by exhausting all 65,536 profiles. Every lemma is then tested on the survivors."""
import pickle,sys,time
from eng import *
n=4; AR=[(a,b) for a in range(n) for b in range(n) if a!=b]; CY=cyc(n,AR); ix={c:i for i,c in enumerate(CY)}; M=len(CY)
P=[[ix[norm(tuple(p[v] for v in c))] for c in CY] for p in itertools.permutations(range(n))]
import array
seen=bytearray(1<<M); reps=[]
tab=[]
for p in P: # split tables
    lo=[0]*1024; hi=[0]*1024
    for x in range(1024):
        for j in range(10):
            if x>>j&1: lo[x]|=1<<p[j]; hi[x]|=1<<p[10+j]
    tab.append((lo,hi))
for x in range(1<<M):
    if seen[x]: continue
    reps.append(x)
    for lo,hi in tab: seen[lo[x&1023]|hi[x>>10]]=1
print('classes',len(reps),flush=True); t=time.time(); surv=[]
for x in reps:
    F=[CY[j] for j in range(M) if x>>j&1]
    r=rnd(n,F,3000)
    if r: check(n,F,r); continue
    r=exh(n,F,AR,1e6)
    if r==0: surv.append(F)
    else: check(n,F,r)
print('survivors',len(surv),round(time.time()-t),flush=True); pickle.dump(surv,open(D+'/surv4.pkl','wb'))
us=[F for F in surv if all(any(a in ca(c) for c in F) for a in AR)]
print('survivors with every arc usable',[len(F) for F in us])
