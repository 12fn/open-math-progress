"""Checks the inequality for U step by step, on the plain model written with individual edge flows and queues.
Best path meets the rest (random digraph, cycles allowed) only at s and d. 
A run counts as finished only if both shares are above 0.99. usage: check_E.py seed runs [long]   (long: 3000/(1-delta) steps, and every run must finish)"""
import sys, random, math
if not __debug__: sys.exit("do not run with -O")
rnd=random.Random(int(sys.argv[1])); runs=int(sys.argv[2]); LONG=sys.argv[3:]==['long']; worst=1e9; ties=0; fin=0; slow=0
for r in range(runs):
    k=rnd.randint(2,6); n=rnd.randint(1,6)
    m={('P',i):rnd.uniform(.6,1) for i in range(1,k)}
    mu=math.prod(m.values()); R=[('R',i) for i in range(n)]
    P=['s']+[('P',i) for i in range(1,k)]+['d']; edges=[(P[i],P[i+1]) for i in range(k)]
    for u in ['s']+R:
        for v in R+['d']:
            if u!=v and (u,v)!=('s','d') and rnd.random()<.5: edges.append((u,v))
    for v in R: m[v]=rnd.uniform(.3,1)
    # best survival through R by Bellman iteration; rescale R losses until below mu
    def best():
        g={'d':1.}
        for _ in range(n+2):
            for v in R: g[v]=max([g.get(v,0)]+[m[v]*g.get(w,0) for (x,w) in edges if x==v])
        return max([0]+[g.get(w,0) for (x,w) in edges if x=='s' and w!=P[1]])
    while best()>=mu*.97:
        for v in R: m[v]*=.95
    f=rnd.uniform(.2,3); b=rnd.uniform(.2,3); dl=rnd.choice([.02,.2,.5] if LONG else [.02,.2,.5,.8,.95]); ep=1-dl
    p={e:10**rnd.uniform(-3,1) for e in edges}
    F={v:rnd.uniform(0,2) for v in m}; B={v:rnd.uniform(0,2) for v in m}
    V=set(m)|{'s','d'}; O={v:[e for e in edges if e[0]==v] for v in V}; I={v:[e for e in edges if e[1]==v] for v in V}
    os_=f+b*mu; is_=b+f*mu; la=[];lc=[]; U0=None
    T=int((3000 if LONG else 60)/ep)+400
    for t in range(T):
        F['s']=f;B['d']=b
        out=sum(p[e] for e in O['s']); inn=sum(p[e] for e in I['d'])
        a=p[edges[0]]/out; c=p[edges[k-1]]/inn
        U=os_/(b*mu)*math.log(p[edges[0]])+is_/(f*mu)*math.log(p[edges[k-1]])-out/(b*mu)-inn/(f*mu)
        U+=ep*(sum(la[len(la)-k+1:])+sum(lc[len(lc)-k+1:])) if t>=k else 0
        if t>k:   # initial ants flushed from the best path
            gain=U-U0; need=ep*((b*mu-arrs)/(b*mu)+(f*mu-arrd)/(f*mu)); worst=min(worst,gain-need)
            assert gain-need>-1e-9,(r,t,gain,need)
        U0=U; la.append(math.log(a)); lc.append(math.log(c))
        fe={};be={}
        for v in V:
            so=sum(p[e] for e in O[v]); si=sum(p[e] for e in I[v])
            for e in O[v]: fe[e]=(F[v]*p[e]/so if v!='d' else 0)
            for e in I[v]: be[e]=(B[v]*p[e]/si if v!='s' else 0)
        arrs=sum(be[e] for e in O['s']); arrd=sum(fe[e] for e in I['d'])
        p={e:max((1-ep)*p[e]+ep*(fe[e]+be[e]),1e-290) for e in edges}
        F={v:m[v]*sum(fe[e] for e in I[v]) for v in m}; B={v:m[v]*sum(be[e] for e in O[v]) for v in m}
    if a>.99 and c>.99: fin+=1
    else: slow+=1
print("runs %d: smallest margin in (E.4) %.1e (rounding), both shares above 0.99 at the end %d, not yet %d"%(runs,worst,fin,slow)); assert fin>runs/2 and (slow==0 or not LONG); print("ALL OK")
