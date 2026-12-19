"""Optional move-level cross-checks for the three kinds of large certificates.
Uses a fresh heap position and checks all moves as they are generated.
No expansion to huge trees. Select the smallest level in each file.
"""
import sys
sys.dont_write_bytecode=True
from collections import defaultdict,Counter
from functools import lru_cache
from array import array
import json
import verify as v
a=v.old

def split_packets(p,bins,pool,bias,move):
    # Explicitly realize the allocation in Section 4.3.
    totals=list(map(len,pool))
    rows=[]
    for x,d in bins:
        k=max((d+p-1)//p,min(d//(p-3),(6*d+3*p-9+bias*d//p)//(6*p-9)))
        h=k*p-d
        i,j=int(h%3==1),int(h%3==2)
        totals[1]-=i;totals[2]-=j
        s=min(h-i-2*j,3*k-h-2*i-j)//3
        rows.append([x,k,h,i,j,s])
    diff=totals[1]-totals[2]
    triples=abs(diff)//3
    pairs=min(totals[1:3])
    for row in rows:
        used=min(triples,row[5]//2)
        row[3 if diff>0 else 4]+=3*used
        row[5]-=2*used
        triples-=used
    for x,k,h,i,j,s in rows:
        used=min(pairs,s)
        i+=used;j+=used;pairs-=used
        t=(h-i-2*j)//3
        for u,n in enumerate((k-i-j-t,i,j,t)):
            assert n>=0
            for _ in range(n):move(pool[u].pop(),x)
    assert triples==pairs==0 and not any(pool)

@lru_cache(None)
def raw(w,m,t,number=None):
    f=f'bank/{w}_{m}_{t}.gz' if number is None else f'wide/{w}_{m}_{number}_20.gz'
    return v.check(v.read(v.here/f),w,m,t,'raw')

def upper(h,t,c):
    if h<7:return
    if (v.here/f'bank/{h+c}_{h}_{t}.gz').exists():
        return raw(h+c,h,t)
    for width,code in ((4,-1),(7,-2)):
        for m in range(7,min(12,h)+1):
            if not (v.here/f'bank/{h+c}_{m}_{code}.gz').exists():continue
            res=upper(h-width,t,c)
            if not res:continue
            mv=list(res[0]);pop=dict(res[1])
            mm,pp=raw(h+c,m,code)
            for r in range(1<<(h-m),2<<(h-m)):
                mv.extend((a.shift(x,r),a.shift(y,r)) for x,y in mm)
                pop.update({a.shift(x,r):n for x,n in pp.items()})
            return mv,pop

def expand(row,blocks,shaves):
    kind,C,L,m,k,q,plans=row
    assert L<=22
    w=C+L if kind==1 else C
    N=2<<L
    # 0 is the tail for X, -1 is its sink
    low=[1<<(L-3),0,1<<(L-6)][kind]
    pos=array('I',[0])*low+array('I',[1])*(N-low+int(kind==1))
    nmoves=0
    def play(x,y):
        nonlocal nmoves
        assert low<=x<N and (low<=y<N or (kind==1 and y==-1))
        d=(C+v.depth(x)) if y==-1 else v.dist(x,y)
        assert pos[x]==d>0 and pos[y]>0,(x,y,pos[x],pos[y],d)
        pos[y]+=pos[x];pos[x]=0
        nmoves+=1

    def do(mv,s):
        for x,y in mv:play(a.shift(x,s),a.shift(y,s))

    def load_top(side):
        got=defaultdict(list)
        r=2+side
        if kind==2:
            level,cert=shaves[2*L-4,2]
            d=L-5-level
            for u in range(r<<d,(r+1)<<d):
                mm=[]
                obj=a.expand_shave(cert,u,mm)
                for x,y in mm:play(x,y)
                for x,b,j in obj:got[b].append(x)
        if kind==1:
            mv,pp=upper(L-5,2-2*side,L+1)
            for x,y in mv:play(v.shift(x,side),v.shift(y,side))
            for x,n in pp.items():got[n].append(v.shift(x,side))
        return got
    P=2*L
    H=[15<<(L-4),1<<L,127<<(L-7)][kind]
    for side in (0,1):
        plan=plans[2*side:] if kind==1 else plans
        delta=(2*side-1) if kind==1 else 0
        b=k-q;n=k*w-H-delta
        Q=15<<(m-3)
        x=(n*(w-1)-15*(n-b)-8*b)%Q
        x+=((b-x)//(2*Q))*Q
        receiver=[[],[]]
        start=(2+side)<<(L-4)
        for count,mv in zip([k-n-b,n-b,x,b-x],blocks):
            for _ in range(count):
                do(mv,start)
                for z in range(1,16):
                    y=a.shift(z,start)
                    if pos[y]:receiver[L-a.depth(y)].append(y)
                start+=1
        top=load_top(1-side)
        for packet,lst in sorted(top.items(),reverse=True):
            # least loaded receivers first
            order=sorted(receiver[0],key=lambda y:pos[y])
            for i,y in enumerate(lst):play(y,order[i%len(order)])
        group=((3-side)<<(L-1-m))+(q>>(m-3))
        for j,(bias,k0,r) in zip([1,0],plan):
            bins=[(z,w-j-pos[z]) for z in receiver[j]]
            count=sum(d for _,d in bins)//Q
            pool=[[] for _ in range(4)]
            for nr in range(count):
                mv,pop=raw(P-j,m,-1,k0+int(nr<r))
                do(mv,group)
                for z in pop:pool[m-a.depth(z)].append(a.shift(z,group))
                group+=1
            split_packets(P-j,bins,pool,bias,play)
            for z,d in bins:
                assert pos[z]==w-j
                if kind==1:play(z,-1)
        assert group==(4-side)<<(L-1-m)
    if kind==1:
        assert pos[-1]==N+1 and nmoves==N
    else:
        assert sum(pos)==N-low
        assert all(x==0 or x+L-a.depth(z)==w for z,x in enumerate(pos))
    return nmoves

if __name__=='__main__':
    blocks=json.loads((v.here/'blocks.json').read_text())
    shaves=a.load_all(False)['shave']
    for f in ('bands','sevens','xs'):
        row=min(v.read(v.here/(f+'.gz')),key=lambda u:u[2])
        n=expand(row,blocks,shaves)
        print(f,row[:3],n,'moves OK',flush=True)
