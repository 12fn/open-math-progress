"""Referee's own checker, PD level. No code or conventions imported from the author.
Diagram = list of 4-tuples of arc labels, counterclockwise, starting at the incoming under-arc,
arcs numbered 1..2n along the knot (KnotTheory/KnotInfo convention)."""
import json,sys,zipfile,io,re,ast,collections
import xml.etree.ElementTree as ET

def ori(pd):
    """role[c]=[..] 'in'/'out' for each port, from arc numbering."""
    m=2*len(pd); R=[]
    for (a,b,c,d) in pd:
        assert (c-a)%m==1 or m==2
        r=['in',None,'out',None]
        if (d-b)%m==1: r[1],r[3]='in','out'
        else:
            assert (b-d)%m==1; r[1],r[3]='out','in'
        R.append(r)
    return R

def glue(pd):
    pos=collections.defaultdict(list)
    for c,row in enumerate(pd):
        for p,x in enumerate(row): pos[x].append((c,p))
    assert all(len(v)==2 for v in pos.values()),'labels'
    E={}
    for u,v in pos.values(): E[u]=v;E[v]=u
    return E

def faces(E,ncross):
    left=set(E);F=[]
    while left:
        s=x=min(left);f=[]
        while x in left:
            left.discard(x);f.append(x)
            c,p=E[x];x=(c,(p-1)%4)
        assert x==s;F.append(f)
    assert len(F)==ncross+2,'nonplanar or disconnected'
    return F

def trace(E,start,rev=False):
    """Relabel: E port gluing; port p of every crossing: 0,2 under strand. start=(c,p) is an entering port.
    returns PD in normal form: crossings numbered by first visit"""
    lab={};order={};x=start;k=1;enter=[]
    n=len(E)//4
    for k in range(1,2*n+1):
        c,p=x
        lab[x]=k; lab[(c,(p+2)%4)]=k%(2*n)+1
        order.setdefault(c,len(order)); enter.append(x)
        x=E[(c,(p+2)%4)]
    assert x==start and len(lab)==4*n,'not a single circuit'
    rows=[None]*n
    ent=set(enter)
    for c,i in order.items():
        s=0 if (c,0) in ent else 2
        assert (c,s) in ent
        rows[i]=tuple(lab[(c,(s+j)%4)] for j in range(4))
    return tuple(rows)

def allforms(E):
    n=len(E)//4
    return {trace(E,x) for x in E}
def oneform(E): return trace(E,min(E))

def r3(E,f):
    """slide move on triangular face f. returns new gluing, or None if the heights are cyclic."""
    cs=[c for c,_ in f]
    if len(set(cs))!=3: return None
    sides=[(x,E[x]) for x in f]      # each side: port at crossing P, port at crossing Q
    # under/over of the side's strand at both ends
    h=[(x[1]%2,y[1]%2) for x,y in sides]
    if not (any(a==b==1 for a,b in h) and any(a==b==0 for a,b in h)): return None
    # A side joins ports x,y. Outer continuation ports x',y' opposite. After the slide the
    # strand meets the two crossings in the opposite order: outer end formerly at x' goes to y,
    # outer end formerly at y' goes to x, and x',y' are joined by the new side.
    ren={}
    new=dict(E)
    opp=lambda z:(z[0],(z[1]+2)%4)
    for x,y in sides:
        ren[opp(x)]=y; ren[opp(y)]=x
    old=[(a,b) for a,b in E.items() if a<b]
    N={}
    def put(a,b):
        assert a not in N and b not in N; N[a]=b;N[b]=a
    inner={z for s in sides for z in s}
    for a,b in old:
        if a in inner:
            assert b in inner; continue
        put(ren.get(a,a),ren.get(b,b))
    for x,y in sides: put(opp(x),opp(y))
    return N

def remove(E,cs):
    """delete crossings cs joining strands straight through"""
    N={}
    for a in E:
        if a[0] in cs: continue
        b=E[a]
        while b[0] in cs: b=E[(b[0],(b[1]+2)%4)]
        N[a]=b
    return N

def neighbours_down(E,k):
    n=len(E)//4
    for f in faces(E,n):
        if len(f)!=k: continue
        cs={c for c,_ in f}
        if len(cs)!=k: continue
        if k==2:
            x=f[0];y=E[x]
            if x[1]%2!=y[1]%2: continue   # clasp, not removable
        yield remove(E,cs)

def is_move(E,F):
    n,m=len(E)//4,len(F)//4
    if n==m:
        w=allforms(F)
        for f in faces(E,n):
            if len(f)==3:
                N=r3(E,f)
                if N:
                    faces(N,n)
                    if oneform(N) in w: return 'R3'
        return None
    if n<m: E,F,n,m=F,E,m,n
    if n-m not in(1,2): return None
    w=allforms(F)
    for N in neighbours_down(E,n-m):
        faces(N,m)
        if oneform(N) in w: return 'R%d'%(n-m)
    return None

def circles(pd,kind):
    """A smoothing joins the regions swept by the over strand turning counterclockwise:
    KnotTheory X[a,b,c,d] -> A: a-b,c-d ; B: a-d,b-c"""
    p={x:x for r in pd for x in r}
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for a,b,c,d in pd:
        for x,y in ([(a,b),(c,d)] if kind=='A' else [(a,d),(b,c)]): p[f(x)]=f(y)
    return len({f(x) for x in p})
def alternating(pd,sw=()):
    """walk the knot: over/under sequence must alternate"""
    n=len(pd);h=[None]*(2*n+1)
    for i,(a,b,c,d) in enumerate(pd):
        s=i in sw
        ov=b if (d-b)%(2*n)==1 else d
        h[a]=0^s; h[ov]=1^s
    s=h[1:]
    return all(s[i]!=s[i-1] for i in range(2*n))

def workbook(path):
    z=zipfile.ZipFile(io.BytesIO(zipfile.ZipFile(path).read('knotinfo_data_complete.xlsx')))
    ss=[''.join(t.itertext()) for t in ET.fromstring(z.read('xl/sharedStrings.xml'))]
    head=None
    for _,x in ET.iterparse(z.open('xl/worksheets/sheet1.xml')):
        if not x.tag.endswith('}row'): continue
        d={}
        for c in x:
            v=c.find('{*}v')
            if v is None: continue
            col=re.match('[A-Z]+',c.get('r')).group()
            d[col]=ss[int(v.text)] if c.get('t')=='s' else v.text
        x.clear()
        if head is None: head=d;continue
        yield {head[k]:v for k,v in d.items() if k in head}
