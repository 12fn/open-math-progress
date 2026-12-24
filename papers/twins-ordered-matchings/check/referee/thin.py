"""Lemma 11: thinning tested nontrivially. In-block orders are +-(one hidden order), so long chains exist and an
artificially small root q' can be used: this exercises batches, caps, labels and the count N <= 4bDS/D_i."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
rng=random.Random(3)
def thin(occ,pos,K,b,plan,qs):
    cur={s:list(v) for s,v in occ.items()}; D=float(K**(b-1)); st=[]
    for i in range(1,b+1):
        u,F=plan[i-1]; q=qs[i-1]; Di=2*D**(1/q); N=len(cur)
        for c in range(i-1,b):
            dg=defaultdict(int)
            for s in cur: dg[s[c]]+=1
            assert max(dg.values())<=D+1e-9
        by=defaultdict(list); 
        for s in cur: by[s[i-1]].append(s)
        deg=defaultdict(int); lab=defaultdict(list); S=cons=0
        for blk in by:
            rem=[s for s in by[blk] if all(deg[(c,s[c])]<Di/2 for c in range(i,b))]; d=len(rem); cons+=d
            if not d: continue
            key=[[pos[e][i] for e in cur[s]] for s in rem]; t=int(d**(1/q)+1e-12)
            if F is None:   # all u-subsets of 2u-1: use the majority side of the hidden sign
                nu=2*u-1; pl=[j for j in range(nu) if d<2 or all((key[x][j]<key[x+1][j])==(key[x][0]<key[x+1][0]) for x in range(d-1))]
                mn=[j for j in range(nu) if j not in pl]; fam=[tuple((pl if len(pl)>=u else mn)[:u])]
            else: fam=F
            ch,mem=lemma2x(key,fam); assert len(ch)>=t
            assert t>=d*Di/(4*D)-1e-9
            for x in ch[:t]:
                s=rem[x]; lab[mem].append(s); S+=1
                for c in range(i,b): deg[(c,s[c])]+=1
        mx=max(deg.values()) if deg else 0; assert mx<=Di+1e-9 and N<=(4+2*(b-i))*D*S/Di+1e-9
        mem=max(lab,key=lambda z:len(lab[z])); st.append((N,cons,S,mx,round(Di,1),len(lab[mem])))
        cur={s:[cur[s][j] for j in mem] for s in lab[mem]}
        for c in range(i):
            g=defaultdict(list)
            for s in cur: g[s[c]].append(s)
            for v in g.values():
                o=[sorted(range(len(v)),key=lambda x:pos[cur[v[x]][j]][c+1]) for j in range(u)]; assert all(z==o[0] for z in o)
        D=Di
    ss=list(cur); ch,(i,j)=lemma2([[pos[e][0] for e in cur[s]] for s in ss],F3)
    return [(cur[ss[x]][i],cur[ss[x]][j]) for x in ch],st
def lemma2x(k,F):
    try: return lemma2(k,F)
    except AssertionError: raise
sub=lambda u:list(itertools.combinations(range(2*u-1),u))
def inst(K,b,m,p,noise):
    T=[s for s in itertools.product(range(K),repeat=b) if rng.random()<p]
    edges=[(t,j) for t in T for j in range(m)]; pos=[[None]*(b+1) for _ in edges]; c=0
    o=list(range(len(edges))); rng.shuffle(o)
    for e in o: pos[e][0]=c; c+=1
    for i in range(b):
        for x in range(K):
            here=[e for e,(t,j) in enumerate(edges) if t[i]==x]; hid={t:rng.random() for t,_ in edges if t[i]==x}; sg=[rng.choice((1,-1)) for _ in range(m)]
            here.sort(key=lambda e:(sg[edges[e][1]]*hid[edges[e][0]]+noise*rng.random()))
            for e in here: pos[e][i+1]=c; c+=1
    occ=defaultdict(list)
    for e,(t,_) in enumerate(edges): occ[t].append(e)
    return occ,pos
for (K,b,m,plan,qs,p) in ((25,2,17,[(5,F51),(3,F53)],(2,2),1),(40,2,17,[(5,F51),(3,F53)],(2,2),.6),(40,2,9,[(5,sub(5)),(3,F53)],(3,2),.8),(9,3,17,[(9,None),(5,None),(3,None)],(2,2,2),.9),(11,3,17,[(9,None),(5,None),(3,None)],(2,1.5,1.5),.9)):
    if b==3: # full 9-of-17 family has 24310 members: only used through a sampled sub-family + single hidden sign so that the chain exists
        pass
    for rep in range(2):
        occ,pos=inst(K,b,m,p,0.0)
        try: prs,st=thin(occ,pos,K,b,plan,qs)
        finally: pass
        used=[e for x in prs for e in x]; w=[e for _,e in sorted((p,e) for e in used for p in pos[e])]
        assert is_twins(w,prs); print(K,b,m,"steps (N,considered,S,maxdeg,D_i,kept)",st,"pairs",len(prs),flush=True)
# Lemma 11 with the true roots q, random orders
for K in (6,12,20):
    occ,pos=inst(K,2,17,1,1e9); st=[]; prs=lemma3_strong(occ,pos,K,2,[(5,F51),(3,F53)],st)
    w=[e for _,e in sorted((p,e) for x in prs for e in x for p in pos[e])]; assert is_twins(w,prs); print("true q",K,st,len(prs))
