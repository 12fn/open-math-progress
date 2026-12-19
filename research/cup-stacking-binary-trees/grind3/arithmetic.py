"""Verify the large finite certificates. Does not import any search code."""
import sys
sys.dont_write_bytecode=True
from collections import Counter, defaultdict
from functools import lru_cache
import verify as v
import packing

W = 1 << 16
def mass(hist):return sum(n*b for b,n in hist.items())
def scaled(hist,k):return Counter({b:n*k for b,n in hist.items()})

class Stock:
    def __init__(self,expand=True,verbose=True):
        self.orig=v.old.load_all(verbose)
        # The inherited loader verifies mixed states too. Drop these so that
        # all subsequent deductions only require moves and the band rule.
        self.orig['lev']={k:level for k,(level,_) in self.orig['shave'].items()}
        self.level=dict(self.orig['lev'])
        self.X=defaultdict(set)
        self.Z={}
        self.by_shape={}
        self.donors={}
        for path in sorted((v.here/'bank').glob('*.gz')):
            w,m,t=map(int,path.stem.split('_'))
            data=v.read(path)
            counts=v.check(data,w,m,t)
            if expand:v.check(data,w,m,t,True)
            self.by_shape[w,m,t]=Counter({w-i:n for i,n in counts.items()})
            if t<0:
                self.band(w,3 if t==-1 else 6,m)
            else:
                assert 0<=t<w-m
                self.Z[m,t,w-m]=True
                if t==1:self.X[w-m].add(m)
        for path in sorted((v.here/'wide').glob('*.gz')):
            p,m,k,tag=map(int,path.stem.split('_'))
            rows=v.read(path)
            counts=v.check(rows,p,m,-1)
            if expand:v.check(rows,p,m,-1,True)
            assert k==sum(counts.values())
            self.donors[p,m,k,tag]=tuple(counts.get(i,0) for i in range(4))
        if verbose:print('Verified',len(self.by_shape),'bank and',len(self.donors),'donor certificates. Expanded:',expand,flush=True)

    def band(self,w,K,L):
        assert K<=L
        self.level[w,K]=min(L,self.level.get((w,K),L))

    def primers(self):
        for p,k in [(89,88),(90,87)]:
            vec=self.donors[p,12,k,35]
            assert min(vec[1],vec[2])*4>=k
        for p,m in [(199,13),(200,14)]:
            pop=self.by_shape[p,m,-1]
            assert min(pop[p-1],pop[p-2])*10>=sum(pop.values())
        for L in (45,100):
            c=L+1
            for l in range(c):
                heights=set()
                for m in range(L-4):
                    if (m,l,c) in self.Z or any(
                        m-k-1 in heights
                        and any((m+c,s,code) in self.by_shape for s in range(7,m+1))
                        for k,code in ((3,-1),(6,-2))):
                        heights.add(m)
                assert L-5 in heights,('primer',L,l)

    @lru_cache(None)
    def upper_Z(self,m,t,c):
        # Reconstruct a population of packets from Z, retaining their sizes.
        if m<7:return
        w=m+c
        if (w,m,t) in self.by_shape:return self.by_shape[w,m,t]
        for width,code in ((4,-1),(7,-2)):
            for L in range(7,min(12,m)+1):
                if (w,L,code) not in self.by_shape:continue
                rest=self.upper_Z(m-width,t,c)
                if rest:
                    return rest+scaled(self.by_shape[w,L,code],1<<(m-L))

    @lru_cache(None)
    def upper(self,kind,L,delta):
        if kind==0:return Counter()
        if kind==1:
            # The receivers of this side are fed by the other side.
            hist=self.upper_Z(L-5,delta+1,L+1)
            assert hist and mass(hist)==(1<<(L-4))+delta
            return hist
        assert kind==2
        w=2*L-4
        _,cert=self.orig['shave'][w,2]
        weight,K,s,pop=v.old.check_shave(cert)
        assert weight==w and K==2 and s<=L-5
        hist=Counter({w-j:n<<(L-5-s) for j,n in pop.items()})
        assert mass(hist)==7<<(L-7)
        return hist

    def match(self,p,m,groups,bins,params):
        # p=2L-j. Packets have sizes p-i, 0<=i<=3.
        # bins maps a remaining demand to its multiplicity.
        bias,k,r=params
        assert all(type(x) is int for x in params)
        assert groups>0 and 0<=r<groups and k>0
        assert mass(bins)==groups*(15<<(m-3))
        supply=[(groups-r)*x for x in self.donors[p,m,k,20]]
        if r:
            for i,x in enumerate(self.donors[p,m,k+1,20]):supply[i]+=r*x
        requests=[]
        used=height=slots=pairs=0
        A,B=supply[1],supply[2]
        for d,num in bins.items():
            assert d>0 and num>0
            lo,hi=(d+p-1)//p,d//(p-3)
            count=(6*d+3*p-9+(bias*d)//p)//(6*p-9)
            n=min(hi,max(lo,count))
            h=p*n-d
            assert n>=1 and 0<=h<=3*n
            requests.append((d,num,n))
            used+=num*n
            height+=num*h
            x,y=int(h%3==1),int(h%3==2)
            A-=num*x;B-=num*y
            a=h-x-2*y
            b=3*n-h-2*x-y
            assert min(a,b)>=0 and a%3==b%3==0
            cap=min(a,b)//3
            slots+=num*cap
            pairs+=num*(cap//2)
        assert used==sum(supply) and height==sum(i*x for i,x in enumerate(supply))
        assert min(A,B)>=0 and (A-B)%3==0
        triples=abs(A-B)//3
        assert pairs>=triples and slots>=2*triples+min(A,B)
        # Verify the actual split by size for every class of identical receivers.
        packing.verify(p,supply,bins,packing.allocate(p,supply,requests))

    def row(self,data):
        kind,c,L,m,k,q,plans=data
        assert all(type(x) is int for x in data[:6])
        assert kind in (0,1,2) and 7<=m<L<=60
        w=c+L if kind==1 else c
        assert w>20 and (kind!=1 or c>=2)
        H=(1<<L) if kind==1 else ((15<<(L-4)) if kind==0 else (127<<(L-7)))
        Q=15<<(m-3)
        assert 0<q<=k<=2*q and q%(1<<(m-3))==0 and q<(1<<(L-4))
        assert len(plans)==(4 if kind==1 else 2)
        b=k-q
        for side,delta in enumerate((-1,1) if kind==1 else (0,)):
            n=k*w-H-delta
            assert b<=n<=k-b
            x=(n*(w-1)-15*(n-b)-8*b)%Q
            x+=((b-x)//(2*Q))*Q
            assert 0<=x<=b
            # Remaining demands at heights 1 and 0. Singles 15, pairs (6,9) or (7,8).
            one=Counter({w-16:n-b,w-10:x,w-9:b-x})
            zero=Counter({w-15:k-n-b,w-6:x,w-7:b-x})
            assert sum(one.values())==n and sum(zero.values())==k-n
            assert mass(one)+mass(zero)+15*q==H+delta
            # Each packet of a particular size is directed to a distinct receiver
            # in each full round; extras to bins with the largest demands.
            rem=+zero
            for a,num in sorted(self.upper(kind,L,delta).items(),reverse=True):
                assert a>0 and num>0 and rem
                full,extra=divmod(num,sum(rem.values()))
                nxt=Counter()
                for d,f in sorted(rem.items(),reverse=True):
                    more=min(extra,f);extra-=more
                    u=d-full*a
                    if more:nxt[u-a]+=more
                    if f>more:nxt[u]+=f-more
                assert extra==0 and mass(nxt)==mass(rem)-a*num
                rem=nxt
            g1=mass(one)//Q
            g0=mass(rem)//Q
            assert (g0+g1)*Q+15*q==15<<(L-4)
            self.match(2*L-1,m,g1,+one,plans[2*side])
            self.match(2*L,m,g0,rem,plans[2*side+1])
        if kind==1:self.X[c].add(L)
        else:self.band(w,3 if kind==0 else 6,L)

    def all_rows(self):
        for fn in ('bands','sevens','xs'):
            rows=v.read(v.here/(fn+'.gz'))
            for data in rows:
                try:self.row(data)
                except Exception:
                    print('Bad row',data);raise
            print('Checked',len(rows),'records in',fn,flush=True)

    def closure(self):
        # First use the old rules alone at the small distances, with bank additions.
        data=dict(self.orig)
        data['lev']=self.level
        data['zdirect']={**self.orig['zdirect'],**self.Z}
        Z=v.old.z_table(data,68,128)
        A=v.old.a_table(data,Z,100)
        assert all((h,t) in A for h in range(4,101) for t in range(min(54,h)+1))
        for c in range(2,56):
            # allow old longer descents if an X is missing
            assert all(v.old.export_run(Z,m,c) for m in range(95,105)),c
        # For each weight w, know a width-4 band at level <= 100.
        gaps=[w for w in range(100,W) if self.level.get((w,3),101)>100]
        print('Weight gaps',len(gaps),gaps[:20],flush=True)
        bad=[]
        for c in range(56,W//2+1):
            # Need m>=c-2 and m+c<W. Once four consecutive heights >=97
            # are proved, the width-4 bands suffice all the way up.
            safe=260 if 267<=c<3000 else 130
            assert safe+c<W
            found=set(self.X[c])
            for m in range(7,safe+1):
                if any(m-k-1 in found
                       and self.level.get((m+c,k),999)<=m for k in (3,6)):
                    found.add(m)
            if any(m not in found for m in range(c-2,safe+1)) or not all(m in found for m in range(safe-3,safe+1)):
                bad.append((c,sorted(self.X[c]),max(found or [-1]),[m for m in range(safe-3,safe+1) if m not in found]))
        print('Columns pending',len(bad),bad[:15],flush=True)
        assert not bad and not gaps
        return gaps,bad
if __name__=='__main__':
    stock=Stock('--expand' in sys.argv)
    stock.primers()
    print('Primers OK',flush=True)
    stock.all_rows()
    stock.closure()
