# referee: writes the job file for circle.cpp.  usage: dump.py plan q|1 seed out r_1 ... r_e   (group size t=f*q; second factor uses a line of params.txt in [E])
import sys,random
from planref import *
PARAMS=W+'joins.txt'
def pats(v,R):
    """pattern code -> (circle number, start of W, start of W')"""
    out={};words=[]
    for row in R[v]:
        for w in (dev(v,row),dev(v,row)[::-1]):
            words.append(w);N=len(w); idx=(np.arange(N)[:,None]+np.arange(6))%N; win=w[idx]; s=np.sort(win,1); dis=(s[:,1:]!=s[:,:-1]).all(1)
            for i in range(v):
                if not dis[i]: continue
                m=np.full(v,6); m[win[i]]=np.arange(6); off=(np.arange(N)-i)%N; J=np.where(dis&(off>=6)&(off<=N-6))[0]
                q=m[win[J]]@(7**np.arange(6))
                for c,j in zip(*[z.tolist() for z in (np.unique(q),J[np.unique(q,return_index=True)[1]])]): out.setdefault(c,(len(words)-1,i,j))
    return words,out
def main():
    plan,q1,seed,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; rs=list(map(int,sys.argv[5:])); random.seed(seed)
    R=loadrows(); txt=open(W+'plans/'+plan+'.txt').read(); assert not check(txt,R); f,a,e,p,red,D,J,cuts,A=parse(txt); k=a+e; assert len(rs)==e
    F=field(p,red); P0=join(F,D[:6],J); x=np.arange(f*f); lab0=[label(F,s,x%f,x//f) for s in D]
    if q1>1:
        z=[list(map(int,l.split())) for l in open(PARAMS)]; z=[y for y in z if y[0]**y[1]==q1][0]; p2,e2=z[:2]; G=field(p2,tuple(z[2:2+e2])); d=z[2+e2:8+e2]; prm=z[8+e2:]
        P1=join(G,d,prm); assert testjoin(G,d,P1) is not None; rest=[s for s in range(q1+1) if s not in d]; random.shuffle(rest); D2=d+rest[:k-6]; assert len(D2)==k==len(set(D2))
        x=np.arange(q1*q1); lab1=[label(G,s,x%q1,x//q1) for s in D2]
    else: P1=[0]; lab1=[[0]]*k
    t=f*q1; assert all(17<=r<=t for r in rs)
    core=[set() for _ in range(k)]
    for T,s,g in cuts:
        for z in g: core[s if T=='G' else z].add(z if T=='G' else int(lab0[z][s]))
    o=open(out,'w'); pr=lambda *z:print(*z,file=o)
    pr(f,q1,k,a,len(cuts))
    for g in range(k):   # surviving labels of every group, coded x0+f*x1; random choice containing the letters used by cuts
        c=sorted(core[g]); 
        if g>=a: rest=[y for y in range(t) if y not in core[g]]; c=c+random.sample(rest,rs[g-a]-len(c))
        else: c=list(range(t))
        pr(len(c),*c)
    pr(*P0); pr(*P1)
    for l in lab0: pr(*l)
    for l in lab1: pr(*l)
    for v in range(a,k+1):
        ws,pt=pats(v,R); pr(v,len(ws))
        for w in ws: pr(*w)
        pr(*pt[sum(6*7**j for j in range(6))])
        for T,s,g in cuts: pr(*(pt[sum(min(h,6)*7**j for j,h in enumerate(g))] if T=='B' else (0,0,0)))
    for (T,s,g),y in zip(cuts,A): pr(int(T=='G'),s,*g,y)
main()
