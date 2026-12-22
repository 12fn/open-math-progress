from functools import lru_cache
import itertools
def run(names,prefix,free,mutual_h):
    ix={c:i for i,c in enumerate(names)}; n=len(names)
    sc=[0]*n; played=set()
    allp=set(itertools.combinations(range(n),2))
    hist=[(ix[a[0]],ix[a[1]]) for a in prefix]
    def st(sc,un,e,mut=False):
        d=[sum(x in f for f in un) for x in range(n)]
        I=[(sc[i],sc[i]+d[i]) for i in range(n)]
        hit=lambda i,j:I[i][0]<=I[j][1] and I[j][0]<=I[i][1]
        if mut:return hit(*e)
        return all(any(hit(i,j) for j in range(n) if j!=i) for i in e)
    un=set(allp); ok=True;okm=True
    for w,l in hist:
        e=(min(w,l),max(w,l)); assert e in un
        ok&=st(sc,un,e); okm&=st(sc,un,e,True); un.remove(e); sc[w]+=1
    d=[sum(x in f for f in un) for x in range(n)]
    @lru_cache(None)
    def on(sc,un):
        if not un:return True
        for e in un:
            if st(sc,un,e):
                r=un-{e}
                if all(on(tuple(s+(i==w) for i,s in enumerate(sc)),r) for w in e):return True
        return False
    un=frozenset(un)
    allsafe={}
    for mut in(False,True):
        c=0
        for wins in itertools.product((0,1),repeat=len(un)):
            res=dict(zip(sorted(un),wins)); g=False
            for order in itertools.permutations(sorted(un)):
                s=list(sc);u=set(un);k=True
                for e in order:
                    if not st(s,u,e,mut):k=False;break
                    u.remove(e); s[e[res[e]]]+=1
                if k:g=True;break
            c+=g
        allsafe[mut]=c
    assert ok and okm and not on(tuple(sc),un) and allsafe[False]==8 and (free==0 or allsafe[True]==8)
    print(prefix,"left",[names[a]+names[b] for a,b in sorted(un)],"I",[(sc[i],sc[i]+d[i]) for i in range(n)],"prefix ok",ok,okm,"online",on(tuple(sc),un),"hindsight ordinary/mutual",allsafe[False],allsafe[True],"of",2**len(un))
run("abcde","ba ca cb db dc ec ed".split(),0,0)
run("abcde","da ea bd eb cd ce de".split(),1,0)
