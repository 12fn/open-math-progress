"""Referee check, written from scratch. Builds patches of the 4.8.8 tiling from coordinates, traces
faces, gets T(1,0) from the q->0 subset expansion (exact integers), and calls enum.cpp to list
every acyclic orientation whose only source is the chosen root."""
import subprocess,sys,math
P={'E':(1,0),'N':(0,1),'W':(-1,0),'S':(0,-1)}
def patch(m,n,wx=False,wy=False):
    V=[(x,y,p) for y in range(n) for x in range(m) for p in 'WSEN']; ix={v:i for i,v in enumerate(V)}
    E=set()
    def add(a,b): E.add((min(ix[a],ix[b]),max(ix[a],ix[b])))
    for x in range(m):
        for y in range(n):
            for a,b in ('EN','NW','WS','SE'): add((x,y,a),(x,y,b))
            if x+1<m or wx: add((x,y,'E'),((x+1)%m,y,'W'))
            if y+1<n or wy: add((x,y,'N'),(x,(y+1)%n,'S'))
    return V,sorted(E,key=lambda e:(e[1],e[0]))
def faces(V,E):
    "bounded faces of a FREE patch, by rotation-system tracing with real coordinates"
    pos=[(4*x+P[p][0],4*y+P[p][1]) for x,y,p in V]; nb=[[] for _ in V]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    for v in range(len(V)): nb[v].sort(key=lambda w:math.atan2(pos[w][1]-pos[v][1],pos[w][0]-pos[v][0]))
    seen=set(); out=[]
    for a in range(len(V)):
        for b in nb[a]:
            if (a,b) in seen: continue
            f=[]; u,v=a,b
            while (u,v) not in seen:
                seen.add((u,v)); f.append(u); L=nb[v]; u,v=v,L[(L.index(u)-1)%len(L)]
            ar=sum(pos[f[i-1]][0]*pos[f[i]][1]-pos[f[i]][0]*pos[f[i-1]][1] for i in range(len(f)))
            if ar>0: out.append(f)
    return out
def T10(nv,E):
    last={}
    for i,(a,b) in enumerate(E): last[a]=last[b]=i
    st={():1}; fr=[]
    canon=lambda s:tuple((d:={}) or [d.setdefault(t,len(d)) for t in s])
    for i,(a,b) in enumerate(E):
        for v in (a,b):
            if v not in fr: fr.append(v); st={s+(max(s,default=-1)+1,):c for s,c in st.items()}
        ia,ib=fr.index(a),fr.index(b); new={}
        for s,c in st.items():
            if s[ia]==s[ib]: continue         # the two terms cancel
            new[s]=new.get(s,0)+c
            t=canon([s[ia] if z==s[ib] else z for z in s]); new[t]=new.get(t,0)-c
        st=new
        for v in (a,b):
            if last[v]==i and v in fr and i<len(E)-1:
                k=fr.index(v); fr.pop(k); new={}
                for s,c in st.items():
                    if s.count(s[k])==1: continue   # isolated block: factor q -> 0
                    t=canon(s[:k]+s[k+1:]); new[t]=new.get(t,0)+c
                st=new
    return abs(sum(c for s,c in st.items() if max(s)==0))
def run(V,E,F,root):
    s=f"{len(V)} {len(E)} {len(F)} {root}\n"+"".join(f"{a} {b}\n" for a,b in E)+"".join(f"{len(f)} "+" ".join(map(str,f))+"\n" for f in F)
    return subprocess.run([sys.argv[1]],input=s,capture_output=True,text=True,check=True).stdout.split()
if __name__=='__main__':
    for m,n,wx,wy in [(1,1,0,0),(2,1,0,0),(2,2,0,0),(3,2,0,0),(2,3,0,0),(4,2,0,0),(2,2,1,0),(2,2,1,1),(3,2,1,0),(3,2,1,1)]:
        V,E=patch(m,n,wx,wy); V0,E0=patch(m,n); F=faces(V0,E0)
        assert sorted(map(len,F))==[4]*(m*n)+[8]*((m-1)*(n-1))
        t=T10(len(V),E)
        roots=range(len(V)) if len(V)<=16 else [0,len(V)//2+1]
        res=[]
        for r in roots:
            cnt,dist,lo,hi=map(int,run(V,E,F,r)[:4]); res.append((cnt,dist)); assert cnt==t,(cnt,t); assert hi<=0 and lo<=0
        bound=435**(m//2*n)*3**(m%2*n)
        free=T10(len(V0),E0); extra=len(E)-len(E0)
        cap=free*(3*m)**(n*bool(wx))*(3*n)**(m*bool(wy))
        assert free<=t<=cap and free<=bound
        if not(wx or wy): assert all(c==d for c,d in res)
        print(f"{m}x{n} wrap={int(wx)}{int(wy)} V={len(V)} E={len(E)} T(1,0)={t} enumerated(all {len(res)} roots)={res[0][0]} distinct bounded-face records={sorted({d for _,d in res})} paper bound={bound if not(wx or wy) else 'free*seam='+str(cap)}",flush=True)
