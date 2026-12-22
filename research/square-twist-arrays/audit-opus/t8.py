from mirror import *
from itertools import product
import random
random.seed(11);f=F
def acc(p):
    r=[F(0)]
    for d in p:r.append(r[-1]+F(d))
    return r
def info(m):
    """pleat geometry: orientation dir for each pleat; twist data"""
    cen={}
    for d in range(len(m.P)):
        if m.kind[d]=='D': cen[d]=(sum(v[0] for v in m.P[d])/len(m.P[d]),sum(v[1] for v in m.P[d])/len(m.P[d]))
    at=defaultdict(dict) # D -> direction -> pleat
    for e in m.pl:
        for d in m.Ds[e]:
            i=m.nb[e].index(d);  # bevel
            ps=m.P[e];cx=sum(v[0] for v in ps)/len(ps)-cen[d][0];cy=sum(v[1] for v in ps)/len(ps)-cen[d][1]
            # direction: axis on which pleat's long side runs
            q=m.long[e];j=m.nb[e].index(q);a,b=ps[j],ps[(j+1)%len(ps)]
            if a[1]==b[1]: at[d]['E' if cx>0 else 'W']=e
            else: at[d]['N' if cy>0 else 'S']=e
    assert all(len(v)==4 for v in at.values())
    return cen,at
def rules(m,short):
    """pair rule per rectangle, plus secondary rule. returns list of (kind, pleats) ; short: function (d1,d2)->bool"""
    cen,at=info(m);R=[];T=[]
    opp=dict(E='W',W='E',N='S',S='N')
    for e in m.pl:
        if len(m.Ds[e])!=2: continue
        d1,d2=m.Ds[e]
        if not short(cen[d1],cen[d2]): continue
        dr=[k for k,v in at[d1].items() if v==e][0]
        per=('N','S') if dr in 'EW' else ('E','W')
        for p in per:
            u,v=at[d1][p],at[d2][p]
            if m.long[u]==m.long[v]: # long sides on the shared rectangle
                R.append((u,v)); T.append((u,e,at[d1][opp[p]]));T.append((v,e,at[d2][opp[p]]))
                assert m.long[u]==m.short[e]
            else: assert m.short[u]==m.short[v]==m.long[e]
    R=sorted({tuple(sorted(r)) for r in R});return R,T
def sat(w,R,T): return all(w[u]!=w[v] for u,v in R) and all(w[j]!=w[h] for u,h,j in T if w[u]==w[h])
if __name__=='__main__':
    for px,py,mar in (([f(5,2)],[4],2),([f(5,2)],[3],2),([f(5,2)],[f(5,2)],2),([f(9,4)],[f(11,4)],2),([f(5,2)],[f(5,2)],3),([f(29,10)],[f(29,10)],2),([f(5,2)]*2,[],2),([f(9,4),f(5,2)],[],2),([f(5,2)]*3,[],2)):
        m=Mirror(acc(px),acc(py),(f(mar),)*4);S=m.solver();R,T=rules(m,lambda a,b:abs(a[0]-b[0])+abs(a[1]-b[1])<3)
        nb=len(m.pl);assert len({x for r in R for x in r})==2*len(R)
        ws=product((0,1),repeat=nb);c=0;loc=0;bad=0;viol=0
        for w in ws:
            sg=dict(zip(m.pl,w));l=sat(sg,R,T);loc+=l
            if nb<=13: r=m.solve(S,sg);c+=r;bad+=(l and not r);viol+=(r and not l)
        print([str(x) for x in px],[str(x) for x in py],'margin',mar,'bits',nb,'R',len(R),'upper',2**(nb-len(R)),'words obeying both rules',loc,'folds',c,'rules ok but no fold',bad,'folds violating',viol,m.stats['layers'],flush=True)
