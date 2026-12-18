# Generator for mix certificates (NOT trusted; checker.py verifies the output).
# State for weight v: (lev, vec): every subtree of height lev (bottom 4 layers, K=3) can be brought to a population
# consisting of vec[j] objects of type (v-j, j), j=0..3.
import json, glob, sys, os, itertools, time
from ortools.sat.python import cp_model
from ortools.linear_solver import pywraplp
from mix import final_pop
MAXM=int(os.environ.get('MAXM','7'))
def edge_list(v0,d,comps):
    """comps: list of class offsets s (one per component). mover (c,i) -> receiver (c2,j): i = s+s2-d, j = v0+s (mod 2); level (v0+s+j)/2"""
    E=[]
    for c,s in enumerate(comps):
        for c2,s2 in enumerate(comps):
            i=s+s2-d
            if not 0<=i<=3: continue
            for j in range(4):
                if (j-v0-s)%2==0: E.append((c,i,c2,j,(v0+s+j)//2))
    return E
def inc(E,c,j): return [(k,(e[0]==c and e[1]==j)+(e[2]==c and e[3]==j)) for k,e in enumerate(E) if (e[0]==c and e[1]==j) or (e[2]==c and e[3]==j)]
def lp(E,nc,yhat,tau_fixed=None):
    """float LP: minimise max deviation of the output distribution from uniform; mixture weights free unless fixed"""
    S=pywraplp.Solver.CreateSolver('GLOP')
    x=[S.NumVar(0,S.infinity(),'') for _ in E]
    if tau_fixed is None:
        tau=[S.NumVar(0,1,'') for _ in range(nc)]; S.Add(sum(tau)==1)
    else: tau=tau_fixed
    for c in range(nc):
        for j in range(4):
            S.Add(sum(x[k]*w for k,w in inc(E,c,j))==tau[c]*yhat[c][j])
    dev=S.NumVar(0,10,'')
    tot=sum(tau[c]*sum(yhat[c]) for c in range(nc))
    for j in range(4):
        o=sum(x[k] for k,e in enumerate(E) if e[3]==j)
        S.Add(o-tot*0.125<=dev); S.Add(tot*0.125-o<=dev)
    S.Minimize(dev)
    st=S.Solve()
    if st not in (S.OPTIMAL,S.FEASIBLE): return None
    return dev.solution_value(),([t.solution_value() for t in tau] if tau_fixed is None else tau_fixed)
def int_solve(E,Y,tl=5.0,devlp=None):
    """exact integer pairing: x_e>=0 integers with incidence = Y (Y[c][j] python ints of any size), output as uniform as possible."""
    nc=len(Y)
    tot=sum(sum(y) for y in Y)
    if tot%2: return None
    k=max(0,tot.bit_length()-24)
    def solve(Yp,obj,lo=0):
        m_=cp_model.CpModel()
        B=sum(sum(y) for y in Yp)+1
        x=[m_.NewIntVar(lo,B,'') for _ in E]
        for c in range(nc):
            for j in range(4):
                m_.Add(sum(x[q]*w for q,w in inc(E,c,j))==Yp[c][j])
        half=sum(sum(y) for y in Yp)//2
        if devlp is None or not obj:
            dv=m_.NewIntVar(0,4*B,'')
            m_.Minimize(dv)
        else:
            dv=int((8*devlp+4e-5)*half)+8
        for j in range(4):
            o=sum(x[q] for q,e in enumerate(E) if e[3]==j)
            m_.Add(4*o-half<=dv); m_.Add(half-4*o<=dv)
        sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=tl; sv.parameters.num_workers=4
        st=sv.Solve(m_)
        if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
        return [sv.Value(v) for v in x]
    if k==0: return solve(Y,True)
    nl=-(-k//28)                      # number of low limbs
    sizes=[k//nl+(1 if q<k%nl else 0) for q in range(nl)]      # limb bit sizes, l=0 lowest; sum = k
    offs=[sum(sizes[:q]) for q in range(nl)]
    Yhi=[[y>>k for y in Yc] for Yc in Y]
    limbs=[[[(Y[c][j]>>offs[l])&((1<<sizes[l])-1) for j in range(4)] for c in range(nc)] for l in range(nl)]
    # connected components of the pair graph on nodes (c,j)
    par_={}
    def find(a):
        while par_.setdefault(a,a)!=a:
            par_[a]=par_[par_[a]]; a=par_[a]
        return a
    for e in E: par_[find((e[0],e[1]))]=find((e[2],e[3]))
    comps_={}
    for c in range(nc):
        for j in range(4): comps_.setdefault(find((c,j)),[]).append((c,j))
    def fixpar(M,lower,lsz=0):
        for nodes in comps_.values():
            if sum(M[c][j] for c,j in nodes)%2:
                c0,j0=max(nodes,key=lambda t:M[t[0]][t[1]])
                if M[c0][j0]==0: return False
                M[c0][j0]-=1
                if lower is not None: lower[c0][j0]+=(1<<lsz)
                else: return False
        return True
    for l in range(nl,0,-1):
        if not fixpar(Yhi if l==nl else limbs[l],limbs[l-1],sizes[l-1]): return None
    if not fixpar(limbs[0],None): return None
    xh=solve(Yhi,True,256)
    if xh is None: xh=solve(Yhi,True,0)
    if xh is None and devlp is not None:
        devlp=None; xh=solve(Yhi,True,256)
        if xh is None: xh=solve(Yhi,True,0)
    if xh is None: return None
    x=[v<<k for v in xh]
    Bd=1<<(28+6)
    for l in range(nl-1,-1,-1):
        m_=cp_model.CpModel()
        xl=[m_.NewIntVar(-Bd if xh[q]>=256 else 0,Bd,'') for q in range(len(E))]
        for c in range(nc):
            for j in range(4):
                m_.Add(sum(xl[q]*w for q,w in inc(E,c,j))==limbs[l][c][j])
        ab=[m_.NewIntVar(0,Bd,'') for _ in E]
        for q in range(len(E)): m_.AddAbsEquality(ab[q],xl[q])
        m_.Minimize(sum(ab))
        sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=tl; sv.parameters.num_workers=4
        st=sv.Solve(m_)
        if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
        for q in range(len(E)): x[q]+=sv.Value(xl[q])<<offs[l]
    if any(v<0 for v in x): return None
    return x
def round_grid(tau,N):
    if N>=2: return [[2*t for t in b] for b in round_grid(tau,-(N-1))]
    N=abs(N)
    G=2**N; n=len(tau)
    base=[int(t*G) for t in tau]
    rem=G-sum(base)
    order=sorted(range(n),key=lambda c:-(tau[c]*G-base[c]))
    b0=list(base)
    for c in order[:rem]: b0[c]+=1
    outs=[b0]
    for c1 in range(n):
        for c2 in range(n):
            if c1!=c2 and b0[c1]>0:
                b=list(b0); b[c1]-=1; b[c2]+=1; outs.append(b)
    return outs
def try_mix(h,S,Ns=(2,3,4,5,6,8),maxstates=2,ntry=3,dmax=2*MAXM,tol=None):
    cands=[]
    for d in range(h%2,dmax,2):
        v0=(h-d)//2
        if v0<8: continue
        for N in Ns:
            lcap=-(-v0//2)-N
            comps=[];info=[]
            for s in range(MAXM):
                for stt in [q for q in S.get(v0+s,[]) if q[0]<=lcap][:maxstates]:
                    comps.append(s); info.append(stt)
            if len(comps)<2: continue
            l=max(st[0] for st in info)
            y=[[c<<(l-st[0]) for c in st[1]] for st in info]
            ref=sum(y[0]); yhat=[[c/ref for c in yc] for yc in y]
            Eall=edge_list(v0,d,comps)
            L0=l+N
            E=[e for e in Eall if e[4]>=L0+1]
            if not E: continue
            r=lp(E,len(comps),yhat)
            if r is None: continue
            best=[]
            def evalt(tt):
                act=[c for c in range(len(comps)) if tt[c]]
                if len(act)<2: return None
                remap={c:a for a,c in enumerate(act)}
                Ea=[(remap[e[0]],e[1],remap[e[2]],e[3],e[4]) for e in E if e[0] in remap and e[2] in remap]
                Y=[[tt[c]*q for q in y[c]] for c in act]
                tot=sum(sum(q) for q in Y)
                r2=lp(Ea,len(act),[[q/tot for q in Yc] for Yc in Y],tau_fixed=[1.0]*len(act))
                if r2 is None: return None
                return (r2[0],tt,act,Ea,Y)
            cur=None
            for tt in round_grid(r[1],N):
                ev=evalt(tt)
                if ev is not None:
                    best.append(ev)
                    if cur is None or ev[0]<cur[0]: cur=ev
            step=2 if N>=2 else 1
            for _ in range(8):
                if cur is None or cur[0]<2e-5: break
                improved=False
                n_=len(comps)
                for c1 in range(n_):
                    for c2 in range(n_):
                        if c1!=c2 and cur[1][c1]>=step:
                            tt=list(cur[1]); tt[c1]-=step; tt[c2]+=step
                            ev=evalt(tt)
                            if ev is not None and ev[0]<cur[0]-1e-9: cur=ev; improved=True
                if not improved: break
                best.append(cur)
            best.sort(key=lambda b:b[0])
            for dev,tt,act,Ea,Y in best[:ntry]:
                x=int_solve(Ea,Y,devlp=dev)
                if x is None: continue
                used=[(e,xv) for e,xv in zip(Ea,x) if xv]
                top=max(e[4] for e,_ in used)
                if top>h: continue
                out=[sum(xv for e,xv in used if e[3]==j)<<(top-L0) for j in range(4)]
                tot=sum(out); rdev=max(abs(o/tot-0.25) for o in out)
                cert={'h':h,'v0':v0,'d':d,'lev':l,'N':N,'L0':L0,'top':top,
                      'classes':[[comps[c],info[c][0],[str(q) for q in info[c][1]],tt[c]] for c in act],
                      'pairs':[[e[0],e[1],e[2],e[3],str(xv)] for e,xv in used],
                      'vec':[str(o) for o in out]}
                cands.append((rdev,top,cert))
                if tol is not None and rdev<=tol: return cands
                if tol is None: break
    return cands
def load_base(pats):
    S={}
    for pat in pats:
        for f in sorted(glob.glob(pat)):
            c=json.load(open(f)); top,vec=final_pop(c)
            S.setdefault(c['h'],[])
            if (top,vec) not in [(a,b) for a,b,_ in S[c['h']]]: S[c['h']].append((top,vec,f))
    return S
def quality(st):
    tot=sum(st[1]); dev=max(abs(c/tot-0.25) for c in st[1])
    return (round(dev,2),st[0])
if __name__=="__main__":
    H0,H1=int(sys.argv[1]),int(sys.argv[2])
    outdir=sys.argv[3] if len(sys.argv)>3 else 'mixc'
    keep=int(sys.argv[4]) if len(sys.argv)>4 else 2
    maxst=int(sys.argv[5]) if len(sys.argv)>5 else 3
    fast=int(sys.argv[6]) if len(sys.argv)>6 else 0
    mod=int(sys.argv[7]) if len(sys.argv)>7 else 1
    rem=int(sys.argv[8]) if len(sys.argv)>8 else 0
    vlo=H0//2-10; vhi=H1//2+10
    S=load_base(['base/K3_h*.json','sched/K3_h*.json'])
    os.makedirs(outdir,exist_ok=True)
    for f in glob.glob(outdir+'/mix_h*.json'):
        hh=int(f.split('mix_h')[1].split('_')[0])
        if not vlo<=hh<=vhi: continue
        c=json.load(open(f))
        if True: S.setdefault(c['h'],[]).append((c['top'],tuple(int(z) for z in c['vec']),f))
    for v in S: S[v].sort(key=quality)
    for h in range(H0,H1+1):
        if h%mod!=rem: continue
        t0=time.time()
        if glob.glob(f'{outdir}/mix_h{h}_*.json'): continue
        c=try_mix(h,S,maxstates=maxst) if not fast else try_mix(h,S,maxstates=maxst,Ns=(16,12,8,5,3,2),ntry=4,tol=1.2e-4)
        if not c: print(h,'NO MIX; have',len(S.get(h,[])),f'{time.time()-t0:.0f}s',flush=True); continue
        c.sort(key=lambda t:(round(t[0],2),t[1],t[0]))
        seen=set(); kept=0
        for rdev,top,cert in c:
            key=(top,tuple(cert['vec']))
            if key in seen: continue
            seen.add(key)
            fn=f'{outdir}/mix_h{h}_{kept}.json'
            json.dump(cert,open(fn,'w'))
            S.setdefault(h,[]).append((top,tuple(int(z) for z in cert['vec']),fn))
            kept+=1
            if kept>=keep: break
        S[h].sort(key=quality)
        rdev,top,cert=c[0]
        print(h,'MIX d',cert['d'],'v0',cert['v0'],'N',cert['N'],'top',top,'dev %.4f'%rdev,'ncand',len(c),'classes',[(cert['v0']+q[0],q[3]) for q in cert['classes']],f'{time.time()-t0:.0f}s',flush=True)
