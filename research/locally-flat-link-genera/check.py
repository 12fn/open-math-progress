"""Standalone checker. Python 3.11+, standard library. Run from the artifact root."""
import hashlib,json,zipfile,csv,collections,math,itertools,sys
from xml.etree import ElementTree as ET
from pathlib import Path
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("assertions required")

def pinned(name,digest):
    p=Path('sources')/name
    assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
    return p

def workbook():
    p=pinned('table.xlsx','cb8f5fd67b9b3ea0c89f33fa49f7e25b317746af8435994b7756328804477d57')
    with zipfile.ZipFile(p) as z:
        shared=[''.join(x.itertext()) for x in ET.fromstring(z.read('xl/sharedStrings.xml'))]
        idx={}
        seen=set()
        for _,r in ET.iterparse(z.open('xl/worksheets/sheet1.xml')):
            if not r.tag.endswith('}row'): continue
            data={}
            for c in r:
                v=c.findtext('{*}v')
                if v is None:continue
                col=c.get('r').rstrip('0123456789')
                data[col]=shared[int(v)] if c.get('t')=='s' else v
            if not idx:idx=data
            elif int(r.get('r'))>2 and data.get('A'):
                d={idx[k]:v for k,v in data.items() if k in idx}
                assert d['name'] not in seen
                seen.add(d['name'])
                x=d['topological_four_genus']
                if x.startswith('['):yield d
                else:assert x.isdigit()
            r.clear()
        assert len(seen)==4188

def release():
    out=[]
    for f,h in [('reference','a949beb612b18204a3e5b911245ad9bffe2ae588d02967d96cbde3c856daad8e'),
                ('after_theoretical_bounds','5f1afde6fef47607f10064edb7999bd4857c8d8d998599e50eb9584dd70db109'),
                ('final_with_band_paths','01f97a9709219189265210425a7bded58cdf5cc6ff31c5c297c69ed7e911bb7f')]:
        with pinned('links_'+f+'.csv',h).open() as src:
            out.append({d['Name'].replace(';',','):d for d in csv.DictReader(src)})
    return out

def parse(s):return json.loads(s.replace('{','[').replace('}',']'))
def pd(d,ref):
    code=parse(d['pd_notation_vector'])
    assert [[i-1 for i in c] for c in code]==json.loads(ref['PD Notation'].replace(';',','))
    signs=json.loads(ref['Crossing Signs'].replace(';',','))
    assert len(signs)==len(code)==int(d['crossing_number'])
    r=int(d['components'])
    assert d['name'].endswith(d['orientation']) and len(parse(d['orientation']))==r-1
    nxt={}
    for (a,b,c,e),s in zip(code,signs):
        nxt[a]=c
        if s>0:nxt[e]=b
        else:nxt[b]=e
    assert sorted(nxt)==list(range(1,2*len(code)+1))
    C=sorted((sorted(c) for c in cycles(nxt)))
    assert len(C)==r and sum(C,[])==sorted(nxt)
    assert all(nxt[x]==y for c in C for x,y in zip(c,c[1:]+c[:1]))
    part={x:i for i,c in enumerate(C) for x in c}
    link=[[0]*r for _ in C]
    ports={};smooth={};entries=[]
    for j,((a,b,c,e),s) in enumerate(zip(code,signs),1):
        assert s in (-1,1)
        x,y=(e,b) if s>0 else (b,e)
        assert nxt[a]==c and nxt[x]==y
        ports[a]=j;ports[x]=-j
        smooth[a]=y;smooth[x]=c
        i,k=part[a],part[x]
        if i!=k:
            link[i][k]+=s
            link[k][i]+=s
        entries.append([a,x])
    assert set(smooth)==set(nxt)==set(smooth.values())
    assert link==[[2*x for x in row] for row in parse(d['linking_matrix'])]
    # Euler test for the PD rotation system
    rot={};edge={}
    for i,c in enumerate(code):
        for k,a in enumerate(c):
            h=(i,k);rot[h]=(i,(k+1)%4)
            if a in edge:
                g=edge.pop(a);edge[h]=g;edge[g]=h
            else:edge[a]=h
    assert len(cycles({h:rot[edge[h]] for h in rot}))==len(code)+2
    return signs,[[ports[a] for a in c] for c in cycles(smooth)]

def cycles(P):
    assert set(P)==set(P.values())
    seen=set();C=[]
    for i in P:
        if i in seen:continue
        j=i;q=[]
        while j not in seen:
            q.append(j);seen.add(j);j=P[j]
        C.append(q)
    return C

def sgn(x):return int(x>0)-int(x<0)
def seifert(data,cycles_only=False):
    signs,discs=data
    # reduced incidence matrix, Gauss-Jordan leftmost pivots, free columns in order
    n=len(signs)
    a=[[int(i in c)-int(-i in c) for i in range(1,n+1)] for c in discs[:-1]]
    piv=[]
    for i in range(n):
        j=len(piv)
        z=next((z for z in range(j,len(a)) if a[z][i]),None)
        if z is None:continue
        a[z],a[j]=a[j],a[z]
        assert abs(a[j][i])==1
        a[j]=[x*a[j][i] for x in a[j]]
        for z in range(len(a)):
            if z!=j:a[z]=[x-a[z][i]*y for x,y in zip(a[z],a[j])]
        piv.append(i)
    assert len(piv)==len(a)
    basis=[]
    for i in range(n):
        if i in piv:continue
        x=[0]*n;x[i]=1
        for j,b in zip(piv,a):x[j]=-b[i]
        assert max(map(abs,x))==1
        basis.append(x)
    if cycles_only:return basis,[j for j in range(n) if j not in piv]
    def segment(x,c):
        vals=[sgn(h)*x[abs(h)-1] for h in c]
        if not any(vals):return
        i,j=vals.index(-1),vals.index(1)
        assert sum(map(abs,vals))==2
        side=lambda a:sgn(c[a])*signs[abs(c[a])-1]
        assert side(i)==side(j)
        return i,j,side(i)
    def pairing(x,y):
        w=-sum(s*u*v for s,u,v in zip(signs,x,y))
        cross=0;opposite=[]
        for c in discs:
            X,Y=segment(x,c),segment(y,c)
            if not X or not Y:continue
            a,b,h=X;u,v,k=Y
            # oriented chords; count endpoints strictly between, half weight at ties
            def weight(t):
                if t in (a,b):return 1
                return 2*int((t-a)%len(c)<(b-a)%len(c))
            cross+=weight(u)-weight(v)
            if h!=k:opposite.append(h)
        if opposite:
            assert len(opposite)==1 and w==0 and cross%2==0
            return 0 if opposite[0]==1 else cross//2
        assert (2*w+cross)%4==0
        return (2*w+cross)//4
    return [[pairing(x,y) for y in basis] for x in basis]

def det(A):
    # Bareiss
    M=[r.copy() for r in A];s=prev=1
    while M:
        z=next((i for i,row in enumerate(M) if row[0]),None)
        if z is None:return 0
        if z:s=-s;M[z],M[0]=M[0],M[z]
        x=M[0][0]
        M=[[(x*a-y[0]*b)//prev for a,b in zip(y[1:],M[0][1:])] for y in M[1:]]
        prev=x
    return s*prev

def inertia(A):
    A=[list(map(Q,r)) for r in A];s=0
    while A:
        i=next((i for i,r in enumerate(A) if r[i]),None)
        if i==None:
            p=next(((i,j) for i,r in enumerate(A) for j,x in enumerate(r) if x),None)
            if p==None:break
            i,j=p
            for k in range(len(A)):A[i][k]+=A[j][k]
            for r in A:r[i]+=r[j]
        r=A[i];s+=sgn(r[i])
        A=[[x-r[k]*y[i]/r[i] for k,x in enumerate(y) if k!=i] for j,y in enumerate(A) if j!=i]
    return s,len(A)
def sub(A,I):return [[A[i][j] for j in I] for i in I]
def pencil(A,t):return [[x*t-A[j][i] for j,x in enumerate(r)] for i,r in enumerate(A)]
def sym(A):return [[-x for x in r] for r in pencil(A,-1)]
def restrict(V,B):
    return [[sum(a*b*v for a,row in zip(x,V) for b,v in zip(y,row)) for y in B] for x in B]
def rank_test(V,B):
    assert len(B)%2==0 and all(len(x)==len(V) and all(type(i)==int for i in x) for x in B)
    W=restrict(V,B)
    k=len(B)//2
    assert all(det(pencil(W,t))==t**k for t in range(-k,k+1))
def gauss(V):
    return sum(1-2*(sum(V[i][j] for i in I for j in I)%2)
               for b in range(1<<len(V)) for I in [[i for i in range(len(V)) if b>>i&1]])

annulus9={'L10n14{1}':[3,-5],'L11n15{0}':[7,-11],'L11n15{1}':[7,-11],
        'L11n30{0}':[2,-15],'L11n30{1}':[7,-11],'L11n39{0}':[2,5],
        'L11n112{0}':[6,-8],'L11n113{1}':[2,-4,-7],'L11n139{1}':[5,8]}
minor4={'L9a20{1}':(66,-1,3,2,-32),'L9a30{1}':(30,1,3,1,-148),
        'L10a63{1}':(70,1,5,1,68),'L11a2{0}':(168,1,3,1,-127)}
def kernel(n,eq):
    v=[0]*n
    for x in eq:v[abs(x)-1]=sgn(x)
    j=eq[0]-1
    assert v[j]==1
    return [[int(i==k)-int(k==j)*v[i] for k in range(n)] for i in range(n) if i!=j]
def compare(d,V,R):
    name=d['name']
    assert d['topological_four_genus']=='[0,1]' or name not in annulus9.keys()|minor4.keys()
    W=parse(d['seifert_matrix'])
    q=len(W)-len(V);assert q%2==0
    # compare normalized determinant polynomials by interpolation
    A,B=sorted((V,W),key=len)
    for t in range(1,len(B)+2):
        assert det(pencil(A,t))*t**(abs(q)//2)==det(pencil(B,t))
    if name in annulus9:
        rank_test(W,kernel(len(W),annulus9[name]))
        g=[s[name]['Genus-4D'] for s in R]
        if name.startswith(('L11n15{','L11n30{')):
            assert g==['[0;1]','1','1'] and R[1][name]['Genus-4D_lower_bound_source']=='nu_s_knotjob'
        elif name=='L11n139{1}':assert g==['1']*3
        else:assert g==['[0;1]']*3
        assert g[-1].replace(';',',')==d['smooth_four_genus']
    if name in minor4:
        assert [s[name]['Genus-4D'] for s in R]==['1']*3 and d['smooth_four_genus']=='1'
        D,s,p,i,b=minor4[name];H=sym(W)
        assert abs(det(H))==D and inertia(H)==(s,0) and D%p==0 and D%(p*p)
        assert det(sub(H,[k for k in range(len(H)) if k!=i-1]))*sgn(det(H))==b
        assert pow(s*b,(p-1)//2,p)==p-1

def verify(d,c,R,also_table=True):
    name=d['name'];V=seifert(pd(d,R[0][name]))
    assert V==c['V'] and all(type(a)==int for row in c['V'] for a in row)
    if also_table:compare(d,V,R)
    H=sym(V);D=abs(det(H));s,z=inertia(H)
    assert (D,s,z)==tuple(int(d[k]) for k in ['determinant','signature','nullity'])
    r=int(d['components']);n=len(V)
    assert (n+1-r)%2==0
    g=(n+1-r)//2
    a,b=json.loads(d['topological_four_genus']);assert b==a+1
    B=c['basis'];rank_test(V,B)
    h=g-len(B)//2
    assert c['cyclic']==h and h in (a,b)
    typ,*args=c['lower']
    t=c['top']
    assert type(h)==type(c['cyclic'])==int and (t is None or type(t)==int)
    assert t==h or typ=='cyclic'
    assert (h==a)==(typ=='sharp')
    if typ in ('sharp','sig'):
        assert abs(s)+z==2*h+r-1
        assert args==([] if typ=='sharp' else [0])
    else:
        assert a==0 and h==1
        if typ=='arf':
            assert not args and gauss(V)==-2**(g+r-1)
            assert all(sum(row)%2==0 for row in parse(d['linking_matrix']))
            assert d['arf_invariant']=='undefined'
        elif typ in ('minor','cyclic'):
            p,i=args
            assert p>2 and all(p%j for j in range(2,math.isqrt(p)+1))
            assert r==2 and D and D%p==0 and 0<=i<n
            m=det(sub(H,[j for j in range(n) if i!=j]))
            assert pow((-1)**g*m,(p-1)//2,p)==p-1
            if typ=='minor':assert D%(p*p)!=0
            else:
                assert D%(p*p)==0 and D%(p**3)!=0 and t in (0,None)
                assert (t==0)==(name in {'L10a69{1}','L10a79{0}'})
        elif typ=='double':
            assert args==[3] and r==3 and D%9==0 and D%27
            assert all(det([row[:j]+row[j+1:] for i,row in enumerate(H) if i!=k])%3==0
                       for k in range(n) for j in range(n))
            assert any(((-1)**g*det(sub(H,I)))%3==2 for I in itertools.combinations(range(n),2*g))
            assert (-1)**g*(det(H)//9)%3==2
        elif typ=='singular':
            assert not args and r==2 and z==1
            assert any(math.isqrt(x)**2!=x for x in
                       (abs(det(sub(H,I))) for I in itertools.combinations(range(n),n-1)))
        else:raise ValueError(typ)
    if name in annulus9:assert t==0 and h==0
    if name in minor4:assert typ=='minor'
    if t is not None:assert a<=t<=b
    prior=d['smooth_four_genus']
    gap=name in {'L11n274{1,0}','L11n274{0,1}'} or (prior.isdigit() and int(prior)>t)
    target=1 if prior=='[0,1]' else int(prior)
    assert t==None or t<=target
    if gap:assert t!=None and t+1==target
    exact=t==target or gap
    return [name,r,d['topological_four_genus'],prior,g,h,t if t!=None else '[0,1]',typ,
            target if exact else '[0,1]','Lee' if gap else 'top' if exact else 'open',
            'yes' if gap else '']

def run(C,table=True):
    R=release()
    rows=[verify(d,C[d['name']],R,table) for d in workbook()]
    assert C.keys()=={r[0] for r in rows} and annulus9.keys()|minor4.keys()<=C.keys()
    print(len(rows),collections.Counter(r[7] for r in rows))
    for i in [1,2,5,6,8,9,10]:print(i,collections.Counter(r[i] for r in rows))
    return rows
def encode(rows):
    import io
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(['name','components','prior_top','prior_smooth','PD_genus','gZ_and_galg','top','lower','smooth','smooth_lower','separation'])
    w.writerows(rows)
    return buf.getvalue()
if __name__=='__main__':
    C=json.load(open('certificates.json'))
    result=encode(run(C))
    if '--write' in sys.argv:Path('results.csv').write_text(result)
    else:assert Path('results.csv').read_text()==result
