"""Independent certificate decoder. Standard library only. Run with python3 -B."""
from pathlib import Path
from collections import Counter, defaultdict
import gzip, json

if not __debug__:
    raise RuntimeError('requires assertions')
ROOT = Path(__file__).resolve().parents[1]
PREV = ROOT.parent
V2 = PREV/'allv2'

def invalid(x):
    raise ValueError(x)

def read(path):
    op = gzip.open if path.suffix == '.gz' else open
    with op(path, 'rt') as f:
        text = f.read()
    # These particular files also shouldn't have boolean or null tokens.
    assert not any(s in text for s in ('true','false','null')), path
    return json.loads(text, parse_float=invalid, parse_constant=invalid)

def dep(x):
    return x.bit_length()-1 if x > 0 else x-1

def distance(x,y):
    # Align endpoints to equal depth, then remove their longest common prefix.
    if x <= 0 or y <= 0:
        return abs(dep(x)-dep(y))
    d = x.bit_length()-y.bit_length()
    if d < 0:
        return -d + 2*(x ^ (y >> -d)).bit_length()
    return d + 2*((x >> d) ^ y).bit_length()

def embed(x,r):
    if x <= 0:
        return r >> (1-x)
    return x + ((r-1) << (x.bit_length()-1))

def play(state,moves):
    for a,b in moves:
        k = state.pop(a)
        assert k == distance(a,b) > 0 and state[b] > 0, (a,b,k)
        state[b] += k
    return state

def complete(c,export=False):
    if export:
        m,l,d = c['m'],c.get('l',1),c['c']
        assert m>=0 and 0<=l<d
        sink=1
        vertices=[embed(x,1<<d) for x in range(1-l,2<<m)] + [sink]
        key=m,l,d
    else:
        h,t=c['h'],c.get('t',0)
        assert 0<=t<=h
        sink=1<<t
        vertices=range(1,2<<h)
        key=h,t
    assert play(dict.fromkeys(vertices,1),c['moves'])=={sink:len(vertices)}
    return key

def direct():
    result=[]
    for loc,pattern,isZ in [(PREV/'certs','direct_h*.json',False),
                              (PREV/'certs_allv','h*_t*.json',False),
                              (V2/'tt','h*_t*.json',False),
                              (V2/'xc','x*.json',True),
                              (V2/'zc','z*.json',True),
                              (ROOT,'z*.json',True),(ROOT,'leaf*.json',False)]:
        tab={}
        for f in sorted(loc.glob(pattern)):
            c=read(f)
            k=complete(c,isZ)
            if loc.name=='certs':
                assert k[1]==0 and f.stem=='direct_h'+str(k[0])
            if loc==ROOT:
                expected='z%d_%d_%d'%k if isZ else 'leaf%d'%k[0]
                assert expected==f.stem and (isZ or k[0]==k[1])
            tab[k]=c['moves']
        result.append(tab)
    r,a,tt,x,z,extra,leaf=result
    assert set(leaf)=={(15,15),(16,16)}
    print('direct inputs by directory',list(map(len,result)),flush=True)
    return r,a|tt,x|z,extra

def inherited():
    """Replay blocks and reserve separately in each of two replicas."""
    best={}
    nr=0
    for folder,pat in [(V2/'sc','*.json'),(PREV/'certs','shave_*.json'),
                        (PREV/'certs_state','*.json')]:
        for path in sorted(folder.glob(pat)):
            f=read(path)
            w,K,s,scale,end=[f[x] for x in ('h','K','L0','L1','Lmax')]
            assert all(type(v)==int for v in (w,K,s,scale,end))
            assert 0<=K<=s<=end
            counts=Counter()
            nb=0
            for claimed,n,moves in f['base']:
                assert type(n)==int and n>0
                pos=play(dict.fromkeys(range(1,2<<K),1),moves)
                pairs=sorted((b,K-dep(x)) for x,b in pos.items())
                assert [list(p) for p in pairs]==sorted(claimed)
                for pair in pairs:
                    counts[pair]+=n
                nb+=n
            assert nb==1<<(s-K)
            last=s
            plan=defaultdict(list)
            for h,(b,j),i,k,u in f['steps']:
                assert all(type(v)==int for v in (h,b,j,i,k,u))
                assert s<h<=end and 0<=j<=K and 0<=i<=K and min(b,k,u)>0
                plan[h].append((b,j,i,k,u<<max(0,h-1-scale)))
                last=max(last,h)
            for h in range(s+1,last+1):
                pool=[counts.copy(),counts.copy()]
                output=Counter()
                for b,j,i,k,n in plan[h]:
                    size=(h-i)+(h-j)
                    for d in (0,1):
                        pool[d][size,i]-=k*n
                        pool[1-d][b,j]-=n
                        output[b+size*k,j]+=n
                for p in pool:
                    assert min(p.values())>=0
                    output.update(p)
                counts=+output
                assert sum(a*n for (a,_),n in counts.items())==((2<<K)-1)<<(h-K)
            assert all(a+j==w and n>0 for (a,j),n in counts.items())
            if (w,K+1) not in best or last<best[w,K+1][0]:
                best[w,K+1]=last,Counter({a:n for (a,j),n in counts.items()}),f
            nr+=1
    print('ordinary band files',nr,'distinct (weight,width)',len(best),flush=True)
    return best

def bounds(m,t):
    assert m>=7 and t>=-2
    low={-2:1<<(m-6),-1:1<<(m-3)}.get(t,1-t)
    return range(low,2<<m)

def collect(a,b,target):
    # Alternating endpoints. After the first move grow a segment by one each time.
    assert a<=target<=b
    for lo,hi,last in [(a,target,target),(target,b,target)]:
        chain=[last]
        while lo<hi:
            if last==hi:
                hi-=1
                last=lo
            else:
                lo+=1
                last=hi
            chain.append(last)
        yield from zip(chain[:0:-1],chain[-2::-1])

def decode(rows):
    """Unroll the DAG. Map the live vertices, select concrete endpoints for
    each operation, play it and retain the resulting vertex map for reuse."""
    history=[]
    for index,row in enumerate(rows):
        if len(row)==2:
            h=7
            t,ms=row
            pos=play(dict.fromkeys(bounds(h,t),1),ms)
        elif len(row)==4:
            flag,t,a,j=row
            h,prior,base,ms=history[-1]
            assert flag=='tail' and prior==0 and t>h-j
            y=next(x for x,v in base.items() if v==a and h-dep(x)==j)
            x=1-(t-dep(y))
            add=list(collect(1-t,0,x))+[(x,y)]
            pos=play(base|dict.fromkeys(range(1-t,1),1),add)
            ms=ms+add
        else:
            left,right,ops=row
            assert 0<=left<index and 0<=right<index
            l,r=history[left],history[right]
            assert l[0]==r[0]
            h=l[0]+1
            if l[1]<0:
                assert l[1]==r[1]
                t=l[1]
            else:
                assert l[1]>=1 and r[1]==0
                t=l[1]-1
            pos={}
            ms=[]
            pool=defaultdict(list)
            for side,(_,_,live,moves) in enumerate([l,r]):
                # Nonpositive indices use signed coordinates, including ancestors
                # above the new root (unlike the positive heap host in embed).
                def shift(x):
                    return x+1 if x<=0 else embed(x,side+2)
                ms.extend((shift(x),shift(y)) for x,y in moves)
                for x,a in live.items():
                    z=shift(x)
                    assert z not in pos
                    pos[z]=a
                    pool[side,h-dep(z),a].append(z)
            joins=[]
            for side,a,j,heights in ops:
                dest=pool[side,j,a].pop()
                for i in heights:
                    src=pool[1-side,i,h-j+h-i].pop()
                    joins.append((src,dest))
            play(pos,joins)
            ms.extend(joins)
        assert min(pos)>0 and all(0<=h-dep(x)<=3 for x in pos)
        assert len(bounds(h,t))==sum(pos.values())==len(ms)+len(pos)
        history.append((h,t,pos,ms))
    return history[-1]

def replay_file(f):
    w,m,t,*rest=map(int,f.stem.split('_'))
    code=-1 if rest else t
    h,actual,pos,ms=decode(read(f))
    assert (m,code)==(h,actual)
    V=bounds(m,code)
    assert all(m-dep(z)+a==w for z,a in pos.items())
    # Independent replay from scratch in flat host coordinates. Include sink.
    if code<0:
        assert play(dict.fromkeys(V,1),ms)==pos
    else:
        assert 0<=t<w-m
        r=1<<(w-m)
        p={embed(x,r):1 for x in V}
        p[1]=1
        play(p,((embed(x,r),embed(y,r)) for x,y in ms))
        assert p==({embed(x,r):a for x,a in pos.items()}|{1:1})
        assert play(p,((embed(x,r),1) for x in pos))=={1:len(V)+1}
    sizes=Counter(pos.values())
    if rest:
        assert sum(sizes.values())==t
    return (w,m,t,*rest),sizes,len(ms)+(len(pos) if code>=0 else 0)

def bank_data():
    both=[]
    for folder in ('bank','wide'):
        data={}
        moves=0
        for f in sorted((ROOT/folder).glob('*.gz')):
            key,p,n=replay_file(f)
            assert key not in data
            data[key]=p
            moves+=n
        print(folder,len(data),'replayed moves',moves,flush=True)
        both.append(data)
    return both

def blocks():
    ms=read(ROOT/'blocks.json')
    got=[]
    for seq in ms:
        live=play(dict.fromkeys(range(1,16),1),seq)
        got.append(sorted((a,3-dep(z)) for z,a in live.items()))
    assert got==[[(15,0)],[(15,1)],[(6,0),(9,1)],[(7,0),(8,1)]]
    return ms

if __name__=='__main__':
    blocks()
    direct()
    inherited()
    bank_data()
