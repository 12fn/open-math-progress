"""Referee check of all 38 strip templates with own geometry code and own transfer.
Coverage is tested on an explicit finite strip, not by residue algebra on the template."""
import json,subprocess,sys,itertools
from math import floor
from concurrent.futures import ThreadPoolExecutor
D=sys.argv[1]
atlas=json.load(open(D+'/atlas.json'));bounds=json.load(open(D+'/bounds.json'))
def lat(name):
    if name in atlas: fs=[[tuple(v) for v in f] for f in atlas[name]]
    else:
        P=[[tuple(v) for v in f] for f in atlas[name[1:]]]
        # face to the left of dart (u -> v)
        left={}
        for a,f in enumerate(P):
            for i,(u,x,y) in enumerate(f):
                v=f[(i+1)%len(f)]; left[(u,v[0],v[1]-x,v[2]-y)]=(a,-x,-y)
        nv=1+max(v[0] for f in P for v in f); fs=[]
        for u in range(nv):
            nb=[k[1:] for k in left if k[0]==u]
            # rotate: face left of (u->v) has predecessor of u = next neighbour ccw
            prev={}
            for f in P:
                for i,(w,x,y) in enumerate(f):
                    if w==u:
                        a=f[i-1];b=f[(i+1)%len(f)]
                        prev[(b[0],b[1]-x,b[2]-y)]=(a[0],a[1]-x,a[2]-y)
            s=nb[0];cyc=[]
            for _ in nb: cyc.append(left[(u,)+s]);s=prev[s]
            assert s==nb[0]; fs.append(cyc)
    adj=set()
    for f in fs:
        for i in range(len(f)):
            u,v=f[i],f[(i+1)%len(f)]
            adj.add((u[0],v[0],v[1]-u[1],v[2]-u[2]));adj.add((v[0],u[0],u[1]-v[1],u[2]-v[2]))
    return fs,adj,1+max(v[0] for f in fs for v in f)
def valid(name,mode,rec):
    fs,adj,b=lat(name);_,m,w,V,E,A=rec;n=len(V);L=16
    at=lambda i,t:(V[i][0],V[i][1]+t,V[i][2])
    sites={at(i,t):(i,t) for i in range(n) for t in range(L)}
    if len(sites)!=n*L: return 'site clash'
    ed=set()
    for i,j,d in E:
        for t in range(L-1):
            u,v=at(i,t),at(j,t+d)
            if (u[0],v[0],v[1]-u[1],v[2]-u[2]) not in adj: return 'nonlattice edge'
            ed.add((u,v));ed.add((v,u))
    if m=='U':
        for f in fs:
            res=set()
            for sy in range(-30,31):
                for sx in range(-6,L+6):
                    g=[(a,x+sx,y+sy) for a,x,y in f]
                    if all((g[i],g[(i+1)%len(g)]) in ed for i in range(len(g))): res.add(sy%w);break
            if len(res)!=w: return 'uncovered face'
    else:
        if {(v,y%w) for v,x,y in V}!={(v,r) for v in range(b) for r in range(w)} or n!=b*w: return 'not a transversal'
        for i in A:
            u=at(i,8)
            if not any((v,u[0],u[1]-(x+t),u[2]-(y-w)) in adj for v,x,y in V for t in range(-10,30)): return 'bad root'
        if not A: return 'no root'
    return b
def growth(rec):
    _,m,w,V,E,A=rec;ed=[list(e) for e in E]+[[a,-1,0] for a in A]
    s=f"{len(V)} {len(ed)} "+' '.join(str(x) for e in ed for x in e)
    r=subprocess.run(['./front2','120','1'],input=s,capture_output=True,text=True,check=True).stdout.split()
    return int(r[0]),float(r[1]),float(r[2])
if __name__=='__main__':
    names=list(atlas)+['d'+k for k in atlas if k not in('S','T','dT')]
    print('templates',2*len(names))
    def job(k):
        n,m=k;rec=json.load(open(f'{D}/data/{n}{m}.json'));b=valid(n,m,rec);assert type(b)==int,(n,m,b)
        sz,lo,hi=growth(rec);p=1/(b*rec[2]);return n,m,rec[2],sz,lo**p,hi**p,bounds[n][m]/1e6
    with ThreadPoolExecutor(3) as ex:
        for n,m,w,sz,lo,hi,q in ex.map(job,[(n,m) for n in names for m in 'LU']):
            ok=(q<lo and lo-q<1.1e-6) if m=='L' else (q>hi and q-hi<1.1e-6)
            print(f'{n+m:7s} w={w:2d} states={sz:6d} growth/vertex in [{lo:.9f},{hi:.9f}] claimed {q:.6f} {"tight-OK" if ok else "MISMATCH"}',flush=True)
