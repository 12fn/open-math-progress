"""Search for the subdivision certificate for M<=8.  usage: search_small_M.py M out.json
Not trusted: check_small_M.py re-verifies everything exactly."""
import sys, json, itertools, numpy as np
from math import comb
from fractions import Fraction as Fr
from collections import Counter
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
CH={4:"4 31 22 211",3:"3 21",2:"2",5:"5 41 32 221 2111",6:"6 51 42 321 2211 21111",
 7:"7 61 52 43 421 331 322 3211 2221 22111 211111",
 8:"8 71 62 53 431 422 332 3221 32111 22211 221111 2111111",
 9:"9 81 72 63 54 531 522 441 432 3321 3222 32211 321111 22221 222111 2211111 21111111"}
def pmul(p,q):
    r=np.zeros((p.shape[0]+q.shape[0]-1,p.shape[1]+q.shape[1]-1),dtype=object)
    for (i,j),c in np.ndenumerate(p):
        if c: r[i:i+q.shape[0],j:j+q.shape[1]]+=c*q
    return r
def ppow(p,n):
    r=np.array([[1]],dtype=object)
    for _ in range(n): r=pmul(r,p)
    return r
def lin(d): # {(i,j):c}
    a=np.zeros((2,2),dtype=object)
    for (i,j),c in d.items(): a[i,j]=c
    return a
CHARTS={"A":(lin({(1,1):1}),lin({(0,1):1})),              # f=s d , d=d         vars (s,d)
        "B":(lin({(0,0):1,(0,1):-1}),lin({(0,0):1,(1,1):-1})), # f=1-h, d=1-r h  vars (r,h)
        "C":(lin({(1,0):1}),lin({(0,0):1,(0,1):-1}))}      # f=f, d=1-g          vars (f,g)
ROOT={"A":(Fr(0),Fr(1),Fr(0),Fr(5,8)),"B":(Fr(0),Fr(1),Fr(0),Fr(5,8)),"C":(Fr(0),Fr(3,8),Fr(0),Fr(3,8))}
def corners(ch,b):
    x0,x1,y0,y1=b
    if ch=="A": return (x0*y0,y0),(x1*y1,y1)
    if ch=="B": return (1-y1,1-x1*y1),(1-y0,1-x0*y0)
    return (x0,1-y1),(x1,1-y0)
def tcmp(f,d,p,q):
    """sign of t(f,d)-p/q"""
    if f==d: l,r=f*q,(1-f)*p
    else: l,r=f**p*(1-f)**q,d**p*(1-d)**q   # t>p/q iff phi(d)<phi(f)
    return (l>r)-(l<r)
def main(M,out):
    chain=[tuple(map(int,s)) for s in CH[M].split()]
    W=[w for w in parts(M) if w not in chain and w!=(1,)*M]
    th=sorted({Fr(a,b) for a in range(1,M) for b in range(1,M+1-a)})
    mids=[th[0]/2]+[(a+b)/2 for a,b in zip(th,th[1:])]+[th[-1]+1]
    def counts(v,t):
        """multiset of (a,b,A): chosen site has a fires, b silent; A fires in total"""
        C=Counter()
        for ys in itertools.product(*[range(a+1) for a in v]):
            m=1
            for vj,a in zip(v,ys): m*=comb(vj,a)
            k=max([(0,0)]*(len(v)<M)+[(a,vj-a) for vj,a in zip(v,ys)],key=lambda q:q[0]-q[1]*t)
            C[k+(sum(ys),)]+=m
        return C
    cert=[];stats={}
    from math import comb as cb
    for ch,(f,d) in CHARTS.items():
        one=lin({(0,0):1}); pw={n:[ppow(p,i) for i in range(M+1)] for n,p in dict(f=f,d=d,F=one-f,D=one-d).items()}
        cache={}
        def mono(a,b,A):
            if (a,b,A) not in cache:
                q=pmul(pmul(pw['d'][a],pw['D'][b]),pmul(pw['f'][A-a],pw['F'][M-A-b])); r=np.zeros((M+1,M+1),dtype=object)
                q=q[:M+1,:M+1]; r[:q.shape[0],:q.shape[1]]=q; cache[a,b,A]=r
            return cache[a,b,A]
        n=M+1
        x0,x1,y0,y1=ROOT[ch]
        def conv(l,h): # power -> Bernstein on [l,h]
            T=np.zeros((n,n))
            for k in range(n):  # x^k = sum_i C(k,i) l^(k-i) (h-l)^i u^i ; u^i -> C(j,i)/C(M,i)
                for j in range(n):
                    T[j,k]=float(sum(cb(k,i)*l**(k-i)*(h-l)**i*Fr(cb(j,i),cb(M,i)) for i in range(k+1)))
            return T
        TX,TY=conv(x0,x1),conv(y0,y1)
        R=np.zeros((len(mids),len(W),len(chain),n,n))
        for si,t in enumerate(mids):
            pol={v:sum(m*mono(*k) for k,m in counts(v,t).items()) for v in W+chain}
            for wi,w in enumerate(W):
                for ci,c in enumerate(chain):
                    q=pol[c]-pol[w]
                    if ch!="C" and q.any():
                        # divide by (1-x): synthetic; then by y^k k<=2
                        q=np.cumsum(q,axis=0); assert not q[-1].any(); 
                        for _ in range(2):
                            if not q[:,0].any(): q=np.hstack([q[:,1:],np.zeros((n,1),dtype=object)])
                    R[si,wi,ci]=TX@q.astype(float)@TY.T
        # subdivision
        def split(R,ax):
            P=np.moveaxis(R,ax,-1).copy(); L=np.empty_like(P); 
            Rr=np.empty_like(P)
            for i in range(n):
                L[...,i]=P[...,0]; Rr[...,n-1-i]=P[...,n-1-i]
                P[...,:n-1-i]=(P[...,:n-1-i]+P[...,1:n-i])/2
            return np.moveaxis(L,-1,ax),np.moveaxis(Rr,-1,ax)
        ntest=0
        stack=[(ROOT[ch],"",np.array([(s,w) for s in range(len(mids)) for w in range(len(W))]).reshape(-1,2),None)]
        R=R.reshape(-1,len(chain),n,n)
        stack=[(ROOT[ch],"",stack[0][2],R)]; nodes=0;maxd=0
        while stack:
            b,path,todo,R=stack.pop(); nodes+=1; maxd=max(maxd,len(path))
            lo,hi=corners(ch,b)
            smin=0; smax=len(mids)-1
            if lo[0]==lo[1] and lo[0] in(0,1): pass
            elif lo==(0,1): pass
            else: smin=sum(tcmp(*lo,p.numerator,p.denominator)>=0 for p in th)
            if hi[0]==hi[1] and hi[0] in(0,1) or hi==(0,1): pass
            else: smax=sum(tcmp(*hi,p.numerator,p.denominator)>0 for p in th)
            if smax<smin: smax=smin
            k=(todo[:,0]>=smin)&(todo[:,0]<=smax); todo=todo[k]; R=R[k]
            if len(todo)==0: continue
            mn=R.min(axis=(2,3)); ci=mn.argmax(axis=1); good=mn[np.arange(len(ci)),ci]>=-1e-15
            for (s,w),c in zip(todo[good],ci[good]): cert.append([ch,path,int(s),W[w],chain[c]])
            todo=todo[~good];R=R[~good]
            if len(todo)==0: continue
            if len(path)>44: print("DEEP",ch,[float(z) for z in b],[(s,W[w],chain[c]) for (s,w),c in zip(todo,ci[~good])][:4]); return
            ax=len(path)%2
            A,B=split(R,2+ax); x0,x1,y0,y1=b
            if ax==0: m=(x0+x1)/2; ba,bb=(x0,m,y0,y1),(m,x1,y0,y1)
            else: m=(y0+y1)/2; ba,bb=(x0,x1,y0,m),(x0,x1,m,y1)
            stack.append((bb,path+"1",todo,B)); stack.append((ba,path+"0",todo,A))
        stats[ch]=(nodes,maxd)
    print("M",M,"lines",len(cert),"stats",stats,flush=True)
    json.dump(dict(M=M,chain=chain,cert=cert),open(out,"w"),separators=(",",":"))
if __name__=="__main__": main(int(sys.argv[1]),sys.argv[2])
