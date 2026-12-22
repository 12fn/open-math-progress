"""Rows my 31^12 run left with one multiplicity only bounded below: settle them exactly over the integers at t=10^9+7."""
import sys,collections
t=10**9+7
def run(v,fn):
    E=[(i,j) for i in range(v) for j in range(i+1,v) if j>1];T={}
    for l in open('../../forced'):
        q=l.split()
        if int(q[0])==v:
            c=list(map(int,q[3:]));T[q[1]+'/'+q[2]]=-c[0]*t**v*(1+t)**(v-1)*sum(x*t**i for i,x in enumerate(c))
    C=collections.Counter()
    for l in open(fn):
        q=l.split()
        if q[3]=='0':continue
        assert q[3]=='1';s=int(q[2]);e=[E[i] for i in range(len(E)) if s>>i&1];fr=[i for i in range(len(E)) if s>>i&1].index(int(q[-1][1:]));m=list(map(int,q[4:-1]))
        # recursive exact value of t^v R; the free edge contributes separately to alpha (present) and slope beta
        def val(free):
            tot={tuple(range(v)):1}
            for i,(a,b) in enumerate(e):
                z=free if i==fr else (-t)**m[i];new=collections.defaultdict(int)
                for p,w in tot.items():
                    new[p]+=w*z
                    x,y=p[a],p[b];q2=p if x==y else tuple(min(x,y) if h in(x,y) else h for h in p);new[q2]+=w*(1-z)
                tot=new
            r=0
            for p,w in tot.items():
                k=len(set(p));r+=w*(-t**(v+1-k)*(1+t)**(2*k-2) if p[0]==p[1] else t**(v-k)*(1+t)**(2*k-3))
            return r
        al=val(0);be=val(1)-al;d=T[q[1]]-al
        if be==0:C['slope zero, '+('FAMILY' if d==0 else 'impossible')]+=1;continue
        if d%be:C['impossible']+=1;continue
        r=d//be;n=0
        while r and r%t==0:r//=t;n+=1
        if r==(-1)**n:C['isolated solution']+=1;print(q[1],s,e,m,'free edge',fr,'multiplicity',n)
        else:C['impossible']+=1
    print(v,dict(C))
run(6,'pad6');run(7,'pad7')
