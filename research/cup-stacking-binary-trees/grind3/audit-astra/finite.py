"""Rebuild F1-F6. Imports only the independent local decoder and stdlib."""
from collections import Counter,defaultdict
from functools import cache
from local import ROOT,read,blocks,direct,inherited,bank_data
W=65536

def scale(pop,n):
    return Counter({a:k*n for a,k in pop.items()})

def mass(pop):
    return sum(a*k for a,k in pop.items())

def split_run(q,limit,items):
    # Intersect a prefix of 'items' slots with q equal intervals of length limit.
    if not limit:
        yield q,0
        return
    filled,part=divmod(items,limit)
    if filled>=q:
        yield q,limit
    else:
        if filled:
            yield filled,limit
        if part:
            yield 1,part
        if q>filled+bool(part):
            yield q-filled-bool(part),0

def allocation(p,stock,bins,z):
    """Construct packets per bin starting with 0/3, rewrite to 1/2.
    Runs are in ascending demand for triples, reverse order for pairs."""
    tab=[]
    need=[stock[p-i] for i in range(4)]
    assert sum(need)==sum(stock.values())
    for d in sorted(bins):
        q=bins[d]
        assert q>0 and d>0
        # Combine nested floors into one division, then clamp.
        n=(p*(6*d+3*p-9)+z*d)//(p*(6*p-9))
        low,high=1+(d-1)//p,d//(p-3)
        assert 0<low<=high
        n=sorted((low,high,n))[1]
        n3,left=divmod(p*n-d,3)
        vec=[n-n3-int(left>0),int(left==1),int(left==2),n3]
        assert min(vec)>=0
        for i,a in enumerate(vec):
            need[i]-=q*a
        tab.append((d,q,vec))
    assert sum(need)==sum(i*a for i,a in enumerate(need))==0
    assert min(need[1:3])>=0 and (need[1]-need[2])%3==0
    j=1 if need[1]>need[2] else 2
    triples=abs(need[1]-need[2])//3
    pairs=min(need[1:3])
    assert sum(q*min(v[0],v[3]) for _,q,v in tab)>=pairs+2*triples
    assert sum(q*(min(v[0],v[3])//2) for _,q,v in tab)>=triples
    mid=[]
    for d,q,v in tab:
        for f,a in split_run(q,min(v[0],v[3])//2,triples):
            vec=v.copy()
            vec[0]-=a*(3-j)
            vec[3]-=a*j
            vec[j]+=3*a
            assert min(vec)>=0
            mid.append((d,f,vec))
            triples-=a*f
    assert triples==0
    out=[]
    left=stock.copy()
    demand=bins.copy()
    for d,q,v in reversed(mid):
        for f,a in split_run(q,min(v[0],v[3]),pairs):
            vec=(v[0]-a,v[1]+a,v[2]+a,v[3]-a)
            assert min(vec)>=0 and f>0 and sum((p-i)*n for i,n in enumerate(vec))==d
            for i,n in enumerate(vec):
                left[p-i]-=n*f
            demand[d]-=f
            pairs-=f*a
            out.append((d,f,vec))
    assert pairs==0 and not any(demand.values()) and not any(left.values())
    return out

def feed(bins,top):
    # Use cumulative ranks rather than decrementing an extras counter.
    total=sum(bins.values())
    for a in sorted(top,reverse=True):
        after=Counter()
        n=0
        for d in sorted(bins,reverse=True):
            t=bins[d]
            # Number of packets landing in ranks [n,n+t) of the cyclic list.
            first=(top[a]+total-1-n)//total
            count=max(0,min(t,top[a]-(first-1)*total-n))
            after[d-first*a]+=count
            if t>count:
                after[d-(first-1)*a]+=t-count
            n+=t
        bins=+after
        assert sum(bins.values())==total and min(bins)>0
    return bins

def initial(w,h,k,q,kind,delta):
    T=15*2**(h-4)
    B=(T,2**h,127*2**(h-7))[kind]+delta
    n1=k*w-B
    n0=k-n1
    paired=k-q
    assert 0<=paired<=min(n0,n1)
    return T,B,n0,n1,paired

def receiver_counts(row,delta):
    kind,c,h,m,k,q,_=row
    w=c+(h if kind==1 else 0)
    Q=15*2**(m-3)
    T,B,n0,n1,b=initial(w,h,k,q,kind,delta)
    # Candidate number of 6+9 blocks is the lower median of feasible choices.
    start=(B-n0*w-(n1-b)*15-8*b)%Q
    assert start<=b
    x=start+((b-start)//Q//2)*Q
    counts=n0-b,n1-b,x,b-x
    assert sum(counts)==q and min(counts)>=0
    return counts

class Tables:
    def __init__(self,old,bank,wide):
        self.old,self.bank,self.wide=old,bank,wide
        self.lev={key:e[0] for key,e in old.items()}
        self.seed=defaultdict(int)
        for w,m,t in bank:
            if t<0:
                self.put(w,1-3*t,m)
            if t==1:
                self.seed[m]|=1<<(w-m)
        self.stats=Counter()
    def put(self,w,width,h):
        self.lev[w,width]=min(self.lev.get((w,width),h),h)
    def primers(self):
        for w,m,n in [(89,12,88),(90,12,87),(199,13,0),(200,14,0)]:
            p=self.wide[w,m,n,35] if n else self.bank[w,m,-1]
            assert mass(p)==15*2**(m-3)
            assert (4 if n else 10)*min(p[w-1],p[w-2])>=sum(p.values())
            print('F1',w,m,tuple(p[w-i] for i in range(4)))
        for L in (45,100):
            # All tails at once, propagated upward from raw whole-tree entries.
            masks=defaultdict(int)
            c=L+1
            for w,m,t in self.bank:
                if w==m+c and t>=0:
                    assert t<c
                    masks[m]|=1<<t
            for m in range(7,L-4):
                for width,code in [(4,-1),(7,-2)]:
                    if any((m+c,h,code) in self.bank for h in range(7,m+1)):
                        masks[m]|=masks[m-width]
            assert masks[L-5]==(1<<c)-1
            print('F2',L,masks[L-5].bit_count(),'tails')
    @cache
    def packets(self,h,t,c):
        # Return an ordered list of shapes so examples can be played on vertices.
        if h<7:
            return None
        w=h+c
        if (w,h,t) in self.bank:
            return [(h,(w,h,t))]
        for width,code in [(4,-1),(7,-2)]:
            for m in range(7,min(h,12)+1):
                shape=w,m,code
                if shape in self.bank:
                    prior=self.packets(h-width,t,c)
                    if prior:
                        return [(h,shape)]+prior
    @cache
    def upper(self,kind,h,delta):
        if kind==0:
            return Counter()
        if kind==2:
            m,p,_=self.old[2*h-4,3]
            top=scale(p,1<<(h-5-m))
            assert mass(top)==7<<(h-7)
        else:
            top=Counter()
            for H,key in self.packets(h-5,delta+1,h+1):
                top.update(scale(self.bank[key],1<<(H-key[1])))
            assert mass(top)==2**(h-4)+delta
        return top
    def plan(self,row,delta):
        kind,c,h,m,k,q,plans=row
        assert 7<=m<h<=60 and 0<q<2**(h-4)
        assert kind in (0,1,2) and (kind!=1 or c>=2)
        assert len(plans)==(4 if kind==1 else 2)
        w=c+(h if kind==1 else 0)
        assert w>20
        T,B,n0,n1,b=initial(w,h,k,q,kind,delta)
        Q=15*2**(m-3)
        assert q*15%Q==0
        singles0,singles1,x,y=receiver_counts(row,delta)
        bins0=+Counter({w-15:singles0,w-6:x,w-7:y})
        bins1=+Counter({w-16:singles1,w-10:x,w-9:y})
        assert sum(bins0.values())==n0 and sum(bins1.values())==n1
        top=self.upper(kind,h,delta)
        assert mass(top)==B-T
        out={}
        free=(T-15*q)//Q
        for j,bins in ((0,feed(bins0,top)),(1,bins1)):
            idx=(2 if delta==1 else 0)+1-j
            z,n,r=plans[idx]
            g,mod=divmod(mass(bins),Q)
            assert mod==0 and 0<=r<g and n>0
            free-=g
            p=2*h-j
            stock=scale(self.wide[p,m,n,20],g-r)
            if r:
                stock.update(scale(self.wide[p,m,n+1,20],r))
            assert mass(stock)==mass(bins)
            rows=allocation(p,stock,bins,z)
            out[j]=g,n,r,rows
            self.stats['classes']+=1
            self.stats['runs']+=len(rows)
            self.stats['bins']+=sum(bins.values())
        assert free==0
        return out
    def records(self):
        for kind,f in enumerate(('bands','xs','sevens')):
            data=read(ROOT/(f+'.gz'))
            for row in data:
                ty,c,h,*_=row
                assert ty==kind
                for delta in ((-1,1) if kind==1 else (0,)):
                    self.plan(row,delta)
                if kind==1:
                    self.seed[h]|=1<<c
                else:
                    self.put(c,4 if kind==0 else 7,h)
            print(f,len(data),self.stats,flush=True)
            del data
    def finish(self):
        # Bit c of layer m = X(m,c). Band mask bit v = available weight v.
        assert all(self.lev[w,4]<=100 for w in range(100,W))
        print('F5',W-100,'weights, worst minimum level',max(self.lev[w,4] for w in range(100,W)))
        byheight=defaultdict(list)
        for (w,d),s in self.lev.items():
            if d in (4,7):
                byheight[s].append((d,w))
        def interval(a,b):
            return (1<<(b+1))-(1<<a)
        full=interval(56,32768)
        long=interval(267,2999)
        short=full^long
        found=defaultdict(int,self.seed)
        available=defaultdict(int)
        tests=0
        for m in range(261):
            for d,w in byheight[m]:
                available[d]|=1<<w
            for d in (4,7):
                if m>=max(7,d):
                    found[m]|=found[m-d] & (available[d]>>m)
            for M,part in ((130,short),(260,long)):
                if m>M:
                    continue
                required=part if m>M-4 else part & ((1<<(m+3))-1)
                assert required & ~found[m]==0,(m,required & ~found[m])
                tests+=required.bit_count()
        print('F6',full.bit_count(),'columns, distinct required (m,c)',tests)

def small(roots,targets,explicit,bank,lev):
    # State bit l means that the tail length l works. Keep just derivable states.
    Z=defaultdict(int)
    for m,t,c in explicit:
        Z[m,c]|=1<<t
    for w,m,t in bank:
        if t>=0:
            Z[m,w-m]|=1<<t
    def widths(m,w):
        return [d for d in (2,3,4,7) if d<=m and lev.get((w,d),10**6)<=m]
    def runs(m,c):
        for t in range(1,min(c,7)):
            if Z[m,c]>>t&1:
                yield t
            if not (Z[m-t,c-t]&1):
                break
    for m in range(129):
        for c in range(1,69):
            mask=Z[m,c]
            for d in widths(m,m+c):
                mask|=Z[m-d,c]
            if m and c<68 and Z[m-1,c+1]&1:
                mask|=Z[m-1,c+1]>>1
            Z[m,c]=mask & ((1<<min(c,7))-1)
    G=Counter()
    for m in range(95,105):
        for c in range(2,56):
            G[next(runs(m,c))]+=1
    R={0}
    A=set()
    for h in range(101):
        if (h,0) in roots or any(h-d in R for d in widths(h,h)):
            R.add(h)
        if h in R:
            A.add((h,0))
        for t in range(1,h+1):
            if (h,t) in targets or any((h-l,t-l) in A for l in runs(h-1,t+1)):
                A.add((h,t))
    need={(h,t) for h in range(4,101) for t in range(min(h,54)+1)}
    assert need<=A and 2 not in R
    print('F4',len(need),'targets, 540 G least lengths',G,flush=True)
    return need,Z

def sweep(tab,base,Z):
    # Second test of the handoff. Carry all X states from small seeds using
    # actual band levels through every weight < W, ignoring M entirely.
    starts=defaultdict(list)
    for (v,d),s in tab.lev.items():
        if d in (4,7) and v<W:
            starts[s].append((v,d))
    active=defaultdict(int)
    last=[0]*8
    solved=[0]*5
    total=finite=below=0
    def low(n):
        return (1<<n)-1
    for h in range(1,W+1):
        m=h-1
        for v,d in starts[m]:
            active[d]|=1<<v
        exports=tab.seed.get(m,0)
        if 100<=m<=104:
            for c in range(2,56):
                assert Z[m,c]&2  # Data actually give X here, stronger than G.
                exports|=1<<c
        for d in (4,7):
            if m>=d:
                exports|=last[(m-d)%8] & (active[d]>>m)
        last[m%8]=exports
        bound=min(m+3,W-m)
        if bound>56:
            deep=low(bound)^low(56)
            assert deep & ~exports==0
            finite+=deep.bit_count()
        if h<4:
            continue
        full=low(h+1)
        if h<=100:
            depthmask=sum(1<<t for t in range(min(54,h)+1) if (h,t) in base)
        else:
            assert solved[(h-4)%5]&1
            if h<W:
                assert tab.lev[h,4]<=h
            depthmask=1
        # Non-root: c=t+1, so shift X bits down one. Invoke Section 3
        # only on the exact range h+t >= W, checking m >= (h+t)/4.
        high=full & ~low(max(1,W-h))
        if high:
            assert 4*m>=h+h
        below+=high.bit_count()
        if h>4:
            depthmask|=(solved[(h-1)%5]<<1)&((exports>>1)|high)
        assert depthmask==full,(h,full^depthmask)
        solved[h%5]=depthmask
        total+=depthmask.bit_count()
    assert total==(W+1)*(W+2)//2-10
    print('sweep through h=W',total,'targets,',finite,'finite deep X,',below,'nonroot large-weight')

if __name__=='__main__':
    blocks()
    print('F3 all four block outputs')
    roots,targets,explicit,_=direct()
    old=inherited()
    tab=Tables(old,*bank_data())
    tab.primers()
    tab.records()
    base,Z=small(roots,targets,explicit,tab.bank,tab.lev)
    tab.finish()
    sweep(tab,base,Z)
    print('PASS')
