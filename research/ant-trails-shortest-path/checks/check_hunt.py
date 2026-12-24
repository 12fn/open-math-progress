"""Independent stepper for the runs that hunt.cpp writes with DUMP=1: edge dictionaries, the source's own variables, equations (1)-(5).
With multiplicative growth the numbers would overflow on long runs. Every quantity is therefore divided by A^50 every 50 steps.
The shares do not change. This also tests the rescaling itself, because hunt.cpp turns growth into leakage from the start.
usage: DUMP=1 hunt ... | check_hunt.py const|add|mult MINIMUM_RUNS"""
import sys
if not __debug__: sys.exit("refuses to run under -O")
mode,need=sys.argv[1],int(sys.argv[2]); assert mode in("const","add","mult"); L=iter(sys.stdin.read().split('\n')); n=0; w=0; longest=0
for l in L:
    if not l.startswith('G '): continue
    x=l.split()[1:]; N,M,s,d=map(int,x[:4]); dl,f0,b0,al,A=map(float,x[4:])
    ed=[]; ph={}; best=[]
    for _ in range(M):
        a,b,p,o=next(L).split(); e=(int(a),int(b),len(ed)); ed.append(e); ph[e]=float(p)
        if o=='1': best.append(e)
    m=[];F=[];B=[]
    for _ in range(N):
        a,b,c=map(float,next(L).split()); m.append(a);F.append(b);B.append(c)
    l=next(L)
    while not l.startswith('R '): l=next(L)
    T,ms=int(l.split()[1]),float(l.split()[2]); longest=max(longest,T)
    OUT=[[e for e in ed if e[0]==v] for v in range(N)]; IN=[[e for e in ed if e[1]==v] for v in range(N)]; off=0
    for t in range(T):
        if mode=='add': F[s],B[d]=f0+al*t,b0+al*t
        elif mode=='mult': F[s],B[d]=f0*A**(t-off),b0*A**(t-off)
        else: F[s],B[d]=f0,b0
        so=[sum(ph[q] for q in OUT[v]) for v in range(N)]; si=[sum(ph[q] for q in IN[v]) for v in range(N)]
        if t==T-1: last=min(min(ph[e]/so[e[0]],ph[e]/si[e[1]]) for e in best)
        fw={e:F[e[0]]*ph[e]/so[e[0]] for e in ed}; bw={e:B[e[1]]*ph[e]/si[e[1]] for e in ed}
        ph={e:max(1e-280,dl*(ph[e]+fw[e]+bw[e])) for e in ed}
        F=[m[v]*sum(fw[e] for e in IN[v]) for v in range(N)]; B=[m[v]*sum(bw[e] for e in OUT[v]) for v in range(N)]
        if mode=='mult' and t%50==49:
            c=A**50; off+=50; ph={e:q/c for e,q in ph.items()}; F=[q/c for q in F]; B=[q/c for q in B]
    assert last==last and abs(last-ms)<=1e-9+1e-7*ms,(last,ms,mode,T); n+=1; w=max(w,abs(last-ms))
assert n>=need,(n,need)
print(mode,"runs compared",n,"longest",longest,"steps, largest difference in the least best-path share %.1e"%w); print("ALL OK")
