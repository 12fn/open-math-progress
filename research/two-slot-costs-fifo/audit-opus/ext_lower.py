"""Search + separate exact verification: every deterministic rule has ratio >= (3+w)/2 for 3<=w<=h.
D=r*b-a with r=(3+w)/2 is affine or convex (b=w) in w, so both end points suffice."""
import sys,json
from fractions import Fraction as F
from itertools import permutations
C=list(permutations(range(3),2))
def serve(s):                       # request page 2
    return [(s,(0,0))] if 2 in s else [((2,s[1]),(1,0)),((s[0],2),(0,1))]
def turn(t,a): return tuple({2:a,a:2}.get(z,z) for z in t)
def gen(w,cap,tie,maxn=4000):
    val=lambda p:p[0]+p[1]*w
    root=tuple([F(0)]*6); ids={root:0}; L=[root]; W=[]
    for k,V in enumerate(L):
        W.append([])
        for a in (0,1):
            B={}
            for s,v in zip(C,V):
                if v is None: continue
                for t,p in serve(s):
                    B.setdefault(turn(t,a),[]).append((v+val(p),tie*p[1],s,p))
            m=min(min(b)[0] for b in B.values()); U=[];wit=[]
            for t in C:
                b=min(B[t]) if t in B else None
                if b is None or b[0]-m>cap: U.append(None)
                else: U.append(b[0]-m); wit.append((t,b[2],b[3]))
            U=tuple(U)
            if U not in ids:
                ids[U]=len(L); L.append(U)
                if len(L)>maxn: return None
            W[k].append((ids[U],wit))
    return L,W
def rate(w): return (3+w)/2
def D(w,a,p): return rate(w)*(p[0]+p[1]*w)-(w if a else 1)
def pots(L,W,w):
    f={(k,s):F(0) for k,V in enumerate(L) for s,v in zip(C,V) if v is not None}
    A=[((k,s),(j,t),D(w,a,p)) for k,r in enumerate(W) for a,(j,wit) in enumerate(r) for t,s,p in wit]
    M=60
    for it in range(len(f)+2):
        ch=False
        for u,v,d in A:
            z=f[v]+d
            if z>f[u]: f[u]=z; ch=True
        if not ch: return f
        if max(f.values())>M: return None
    return None
def verify(rows,lo,hi):
    # rows: list of [entries,j0,j1]; entry=(x,y,philo,phihi). independent of the search above.
    n=0
    for V,*J in rows:
        assert V and all(x!=y and 0<=x<3 and 0<=y<3 and u>=0 and v>=0 for x,y,u,v in V)
        for a in (0,1):
            T=rows[J[a]][0]; assert T
            for x,y,u,v in T:
                good=False
                for X,Y,U,Vv in V:
                    moves=[(X,Y,0,0)] if 2 in (X,Y) else [(2,Y,1,0),(X,2,0,1)]
                    for p,q,c,d in moves:
                        sw=lambda z:a if z==2 else 2 if z==a else z
                        if (sw(p),sw(q))!=(x,y): continue
                        if all(old-new>=(3+w)/2*(c+d*w)-(w if a else 1) for w,old,new in((lo,U,u),(hi,Vv,v))): good=True
                assert good; n+=1
    return n
if __name__=='__main__':
    lo=F(3)
    for h in sys.argv[1:]:
        hi=F(h); done=None
        for w in (F(3),(lo+hi)/2,hi,(3*lo+hi)/4,(lo+3*hi)/4):
            for cap in (F(1),F(3,2),F(2),F(5,2),F(3),w,F(4),F(9)):
                for tie in (1,-1):
                    g=gen(w,cap,tie)
                    if not g: continue
                    f=pots(*g,lo); e=pots(*g,hi) if f else None
                    if f and e and (done is None or len(g[0])<len(done[0])):
                        L,W=g
                        rows=[[[(*s,f[k,s],e[k,s]) for s,v in zip(C,V) if v is not None],W[k][0][0],W[k][1][0]] for k,V in enumerate(L)]
                        done=(rows,w,cap,tie)
        if done:
            rows=done[0]; print('h',h,'rows',len(rows),'obligations',verify(rows,lo,hi),'w,cap,tie',*done[1:],flush=True)
            json.dump([[[[x,y,str(u),str(v)] for x,y,u,v in V],a,b] for V,a,b in rows],open('ext_lower_%s.json'%h.replace('/','_'),'w'))
        else: print('h',h,'none',flush=True)
