"""Independent coverage test: random switch walks in the class of connected cubic
girth>=5 graphs on 28 vertices; every visited graph passing an independently coded
version of the local (theta) filter must be isomorphic to a census representative."""
import sys, random, glob, time, pickle, os
import pynauty
N=28
def cert_from_masks(m):
    g=pynauty.Graph(N, adjacency_dict={i:[j for j in range(N) if m[i]>>j&1] for i in range(N)})
    return pynauty.certificate(g)
def cert_adj(adj):
    return pynauty.certificate(pynauty.Graph(N, adjacency_dict={i:list(adj[i]) for i in range(N)}))
def cycles_upto(adj, L=8):
    cyc=[]
    for s in range(N):
        stack=[(s,[s])]
        while stack:
            u,p=stack.pop()
            for w in adj[u]:
                if w==s and len(p)>=3:
                    if p[1]<p[-1]: cyc.append(p)
                elif w>s and w not in p and len(p)<L:
                    stack.append((w,p+[w]))
    return cyc
def connected(adj):
    seen={0};st=[0]
    while st:
        u=st.pop()
        for w in adj[u]:
            if w not in seen: seen.add(w);st.append(w)
    return len(seen)==N
def classify(adj):
    """return (girth or 99 if >8, passes_filter)"""
    cyc=cycles_upto(adj)
    if not cyc: return 99, True
    g=min(len(c) for c in cyc)
    if g<5: return g, False
    sets=[frozenset(c) for c in cyc]
    for i in range(len(sets)):
        for j in range(i):
            T=sets[i]|sets[j]
            if len(T)>9: continue
            if len(T)<9: return g, False
            ind=sum(1 for v in T for w in adj[v] if w in T)//2
            if ind!=10: return g, False
            ext=[w for v in T for w in adj[v] if w not in T]
            if len(ext)!=7 or len(set(ext))!=7: return g, False
            es=set(ext)
            if any(w in es for v in ext for w in adj[v]): return g, False
    return g, True
def load_census(pat):
    S=set()
    for f in sorted(glob.glob(pat)):
        for l in open(f):
            S.add(cert_from_masks(list(map(int,l.split()))))
    return S
def walk(start, steps, rng, constrained, db, stats):
    adj=[set(x) for x in start]
    edges=[(i,j) for i in range(N) for j in adj[i] if i<j]
    for _ in range(steps):
        stats['prop']+=1
        (a,b),(c,d)=rng.sample(edges,2)
        if len({a,b,c,d})<4: continue
        if rng.random()<0.5: c,d=d,c
        # replace ab,cd by ac,bd
        if c in adj[a] or d in adj[b]: continue
        adj[a].remove(b);adj[b].remove(a);adj[c].remove(d);adj[d].remove(c)
        adj[a].add(c);adj[c].add(a);adj[b].add(d);adj[d].add(b)
        ok=connected(adj)
        if ok:
            g,f=classify(adj)
            ok = g>=5 and (f or not constrained)
        if not ok:
            adj[a].remove(c);adj[c].remove(a);adj[b].remove(d);adj[d].remove(b)
            adj[a].add(b);adj[b].add(a);adj[c].add(d);adj[d].add(c)
            continue
        stats['acc']+=1
        edges=[(i,j) for i in range(N) for j in adj[i] if i<j]
        if f:
            key='g5' if g==5 else 'g6' if g==6 else 'g7'
            cert=cert_adj(adj)
            stats['hit_'+key]+=1
            if cert not in db[key]:
                stats['MISSING_'+key]+=1
                print('MISSING', key, [sorted(x) for x in adj], flush=True)
            else:
                stats.setdefault('distinct_'+key,set()).add(cert)
if __name__=='__main__':
    seed=int(sys.argv[1]); minutes=float(sys.argv[2])
    rng=random.Random(seed)
    t=time.time()
    db={'g5':load_census('../census/g5-*'),'g6':load_census('../census/g6-*'),
        'g7':set(cert_from_masks(list(map(int,l.split()))) for l in open('../base/cert/g7.txt'))}
    print('loaded',{k:len(v) for k,v in db.items()},round(time.time()-t,1),'s',flush=True)
    # sanity: filter on a sample of census graphs, girth check
    files={'g5':sorted(glob.glob('../census/g5-*')),'g6':sorted(glob.glob('../census/g6-*'))}
    bad=0;cnt=0;starts=[]
    for key in ('g5','g6'):
        for f in rng.sample(files[key],10):
            lines=open(f).read().split('\n')[:-1]
            for l in rng.sample(lines,30):
                m=list(map(int,l.split()));adj=[[j for j in range(N) if m[i]>>j&1] for i in range(N)]
                g,ok=classify(adj);cnt+=1
                if not(ok and g==int(key[1]) and connected(adj)): bad+=1
                starts.append(adj)
    print('census self-check',cnt,'bad',bad,flush=True)
    from collections import Counter
    stats=Counter()
    end=t+minutes*60; it=0
    while time.time()<end:
        st=rng.choice(starts)
        walk(st, 300, rng, constrained=(it%4!=3), db=db, stats=stats); it+=1
        if it%20==0:
            print({k:(len(v) if isinstance(v,set) else v) for k,v in stats.items()},round(time.time()-t),flush=True)
    print('FINAL',{k:(len(v) if isinstance(v,set) else v) for k,v in stats.items()},flush=True)
