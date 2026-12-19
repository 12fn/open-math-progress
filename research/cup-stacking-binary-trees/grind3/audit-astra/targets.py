"""Build real plays from the proof, including targets off the left spine."""
from functools import cache
from array import array
from collections import defaultdict,Counter
import random, sys
from local import ROOT,read,play,direct,inherited,dep,embed,distance,decode

class Board:
    def __init__(self,h,low=1,c=None):
        self.end=2<<h
        self.low=low
        self.c=c
        self.pos=array('I',[0])*low + array('I',[1])*(self.end-low)
        self.sent=1 if c else 0
        self.n=0
    def jump(self,a,b):
        assert self.low<=a<self.end
        k=self.pos[a]
        assert k
        if b==-1:
            assert self.c and k==self.c+dep(a)
            self.sent+=k
        else:
            assert self.low<=b<self.end and self.pos[b] and distance(a,b)==k,(a,b,k)
            self.pos[b]+=k
        self.pos[a]=0
        self.n+=1
    def install(self,root,ms):
        jump=self.jump
        for x,y in ms:
            jump(embed(x,root),embed(y,root))

def descendants(v,d):
    return range(v<<d,(v+1)<<d)

@cache
def template(key):
    w,m,t,*tag=key
    folder='wide' if tag else 'bank'
    path=ROOT/folder/('_'.join(map(str,key))+'.gz')
    h,code,pos,ms=decode(read(path))
    assert m==h and code==(-1 if tag else t)
    assert all(b+m-dep(x)==w for x,b in pos.items())
    if tag:
        assert len(pos)==t
    return pos,ms

@cache
def old_band(w,d):
    s,expected,f=OLD[w,d]
    K=d-1
    assert s<=18
    steps=defaultdict(list)
    for h,(b,j),i,k,u in f['steps']:
        steps[h].append((b,j,i,k,u<<max(0,h-1-f['L1'])))
    base=[]
    for pop,n,seq in f['base']:
        base.extend([seq]*n)
    ms=[]
    def build(v,h):
        if h==K:
            seq=base[v%len(base)]
            ms.extend((embed(x,v),embed(y,v)) for x,y in seq)
            live=play(dict.fromkeys(range(1,2<<K),1),seq)
            inv=defaultdict(list)
            for x,b in live.items():
                inv[b,K-dep(x)].append(embed(x,v))
            return inv
        children=[build(2*v,h-1),build(2*v+1,h-1)]
        out=defaultdict(list)
        for b,j,i,k,n in steps[h]:
            a=h-j+h-i
            for src,dst in (children,children[::-1]):
                for _ in range(n):
                    r=dst[b,j].pop()
                    for _ in range(k):
                        ms.append((src[a,i].pop(),r))
                    out[b+k*a,j].append(r)
        for p in children:
            for key,vs in p.items():
                if vs:
                    out[key].extend(vs)
        return out
    inv=build(1,s)
    pos={v:b for (b,j),vs in inv.items() for v in vs}
    assert Counter(pos.values())==expected
    assert play(dict.fromkeys(range(1<<(s-K),2<<s),1),ms)==pos
    return pos,ms

def init():
    global OLD,ROOTS,A,Z,BANK,BANDS,EXTRA
    OLD=inherited()
    ROOTS,A,Z,EXTRA=direct()
    BANK={tuple(map(int,p.stem.split('_'))) for p in (ROOT/'bank').glob('*.gz')}
    BANDS={k:(s,None) for k,(s,_,_) in OLD.items()}
    for w,m,t in sorted(BANK):
        if t<0:
            key=w,1-3*t
            if key not in BANDS or m<BANDS[key][0]:
                BANDS[key]=m,(w,m,t)

def fit(w,h):
    for d in (4,7,3,2):
        if d<=h and (w,d) in BANDS and BANDS[w,d][0]<=h:
            yield d

@cache
def export(m,l,c):
    if (m,l,c) in Z:
        return 'direct'
    if (m+c,m,l) in BANK:
        return 'bank'
    for d in fit(m+c,m):
        if export(m-d,l,c):
            return d
    if l<6 and m and export(m-1,l+1,c+1) and export(m-1,0,c+1):
        return 'split'

@cache
def target(h,t):
    if t==0:
        if not h or (h,0) in ROOTS:
            return 'root'
        for d in fit(h,h):
            if target(h-d,0):
                return d
    elif (h,t) in A:
        return 'direct'
    else:
        # Longest valid descent, deliberately unlike the reference search.
        for l in range(min(6,t),0,-1):
            if target(h-l,t-l) and export(h-1,l,t+1) and all(
                    export(h-1-i,0,t+1-i) for i in range(1,l)):
                return l

def shave(board,g,m,d,w,sink):
    s,key=BANDS[w,d]
    pos,ms=template(key) if key else old_band(w,d)
    for r in descendants(g,m-s):
        board.install(r,ms)
        for x in pos:
            board.jump(embed(x,r),sink)

def solution(h,t,sink,board=None):
    if board is None:
        board=Board(h)
    stats=Counter()
    def doZ(g,m,l,c,path):
        # path[i] is i steps from g towards the sink for i through l.
        assert len(path)==l+1 and path[0]==g and distance(g,sink)==c
        how=export(m,l,c)
        stats['Z '+str(how)]+=1
        if how=='direct':
            def remap(x):
                if x==1:
                    return sink
                if dep(x)<c:
                    return path[c-dep(x)]
                return x+((g-2**c)<<(dep(x)-c))
            for x,y in Z[m,l,c]:
                board.jump(remap(x),remap(y))
        elif how=='bank':
            pos,ms=template((m+c,m,l))
            def phi(x):
                return embed(x,g) if x>0 else path[1-x]
            for x,y in ms:
                board.jump(phi(x),phi(y))
            for x in pos:
                board.jump(phi(x),sink)
        elif how=='split':
            doZ(g*2,m-1,l+1,c+1,[g*2]+path)
            doZ(g*2+1,m-1,0,c+1,[g*2+1])
        else:
            assert type(how)==int
            shave(board,g,m,how,m+c,sink)
            doZ(g,m-how,l,c,path)
    def doA(H,T):
        l=target(H,T)
        g=sink>>T
        if T==0:
            if l=='root':
                if H:
                    board.install(g,ROOTS[H,0])
            else:
                shave(board,g,H,l,H,g)
                doA(H-l,0)
        elif l=='direct':
            # Flip the same bit on every edge at a given depth.
            mask=sink-(g<<T)
            def phi(v):
                shift=T-dep(v)
                return embed(v,g) ^ (mask>>shift if shift>=0 else mask<<-shift)
            for x,y in A[H,T]:
                board.jump(phi(x),phi(y))
        else:
            assert 1<=l<=T
            stats['run '+str(l)]+=1
            doA(H-l,T-l)
            for i in reversed(range(l)):
                child=(sink>>(T-i-1))^1
                tail=0 if i else l
                doZ(child,H-i-1,tail,T-i+1,[child]+[sink>>(T-j) for j in range(tail)])
    assert dep(sink)==t
    doA(h,t)
    assert board.n==(2<<h)-2 and board.pos[sink]==board.n+1
    return board.n,stats

def cases(small):
    rng=random.Random(386962)
    if small:
        for h in range(4,21):
            moves=0
            for t in range(h+1):
                moves+=solution(h,t,(1<<t)+rng.getrandbits(t))[0]
            print('all depths',h,moves,flush=True)
        return
    for h,t in [(21,0),(21,21),(22,22),(23,23)]+[
            (h,rng.randrange(1,h)) for h in (21,21,22,22,23,23)]:
        r=(1<<t)+rng.getrandbits(t)
        print('h,t,sink',h,t,r,*solution(h,t,r),flush=True)

if __name__=='__main__':
    init()
    # Check that the short proof of the first two leaves uses available levels.
    for m,c in [(6,16),(7,16),(7,17)]:
        assert (m,1,c) in EXTRA
        assert all(OLD[m+c+i,4][0]<=m+i for i in (4,8))
    print('short chains OK',flush=True)
    cases('--small' in sys.argv)
