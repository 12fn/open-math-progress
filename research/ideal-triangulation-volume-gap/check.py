"""Check all PD identifications, angle structures, intervals, and tables."""
import csv, hashlib, re, sys, json, lzma
from importlib.metadata import version
from pathlib import Path
from collections import Counter
import database_knotinfo
from metrics import ROOT, constants, geometry, arb, fmpq
from topology import replay, count, require
from gapcheck import check_gap

scale=10**12
def inputs():
    require(version('database_knotinfo')=='2026.12.16','database release')
    source=Path(database_knotinfo.__file__).parent/'csv_data/knotinfo_data_complete.csv'
    with source.open('rb') as fp:
        digest=hashlib.file_digest(fp,'sha256').hexdigest()
    require(digest=='cd580442a521e35971680dfc233992ec88e44bc173de17b8eb1bcea22a65366a','KnotInfo table')
    selected={}
    with source.open(encoding='utf8') as fp:
        for row in csv.DictReader(fp,delimiter='|'):
            entry=row['tetrahedral_census_name']
            if not entry.startswith('[[10,'):continue
            m=re.fullmatch(r'\[\[10, ([0-9]+)\], hyperbolic, not in census\]',entry)
            name=row['name']
            require(m and name not in selected,'entry')
            selected[name]=(int(m[1]),json.loads(row['pd_notation']))
    require(len(selected)==2772,'selection')
    return selected

def certificates():
    """One JSON object per line. The PD code is not stored: it comes from the
    installed KnotInfo release, so a certificate is always checked against it."""
    with lzma.open(ROOT/'certificates.jsonl.xz','rt',encoding='utf8') as fp:
        found=[json.loads(line) for line in fp]
    byname={c['name']:c for c in found}
    require(len(byname)==len(found),'repeated certificate')
    return byname

def floor12(t):
    k=int((t*scale).floor().unique_fmpz())
    require(k<t*scale<k+1,'interval')
    return k

def dec(k):
    return f'{k//scale}.{k%scale:012d}'

def check_pd(pd):
    """Check a connected planar rotation system with a single link component."""
    half={}
    for i,c in enumerate(pd):
        require(len(c)==4,'crossing')
        for j,a in enumerate(c):half.setdefault(a,[]).append((i,j))
    swap={}
    for x,y in half.values():swap[x]=y;swap[y]=x
    def cycles(turn):
        left=set(swap)
        total=0
        while left:
            x=min(left)
            total+=1
            while x in left:
                left.remove(x)
                i,j=swap[x]
                x=(i,(j+turn)%4)
        return total
    require(cycles(2)==2 and cycles(1)==len(pd)+2,'knot on sphere')

def verify(k,inputrow,c):
    N,pd=inputrow
    require(k==c['name'],'certificate name')
    check_pd(pd)
    T=replay(c,pd)
    m=count(T)
    v,loss=constants()
    V=geometry(T,c['angles'])
    n=int((V/v).ceil().unique_fmpz())
    gap=n*v-V
    require(0<gap<v,'Thurston rounding')
    name='volume'
    lb=n
    for threshold,label in [(loss,'delta'),(5*loss/2,'five-halves'),(arb(fmpq(78,1000)),'star')]:
        if gap<threshold:
            name=label
            lb=n+1
            break
        require(gap>threshold,'undecided threshold')
    require(lb<=m<=N,'endpoints')
    lo=floor12(V)
    g=floor12(gap)
    return (k,N,dec(lo),dec(lo+1),n,dec(g),dec(g+1),name,lb,m,c['signature'],
            'yes' if lb==m else 'open',N-m)

header='knot KnotInfo_upper V_lo V_hi Thurston gap_lo gap_hi lower_method lower upper isosig exact saved'
def table(rows):
    return '\t'.join(header.split())+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in rows)

def tables(rows):
    exact=[r for r in rows if r[11]=='yes']
    print('lower method',Counter(r[7] for r in rows))
    print('exact',len(exact),Counter(r[7] for r in exact))
    print('width',Counter(r[9]-r[8] for r in rows))
    print('lower below ten',[r[0] for r in rows if r[8]<10])
    print('improvements',[(r[0],r[1],r[8],r[9]) for r in rows if r[-1]])
    small=[r for r in exact if r[9]<=12]
    ten=[r for r in rows if r[11]=='open' and r[9]==11]
    print('exact of size 11 or 12:',len(small),' open with upper bound 11:',len(ten))
    # Every count quoted in README.md.
    require(Counter(r[7] for r in rows)=={'volume':2580,'delta':45,'five-halves':61,'star':86},'method counts')
    require(Counter(r[7] for r in exact)=={'volume':286,'delta':25,'five-halves':31,'star':44},'exact counts')
    require(Counter(r[9]-r[8] for r in rows)=={0:386,1:2163,2:222,3:1},'width counts')
    require([r[-1] for r in rows if r[-1]]==[1]*14,'improvements')
    require(len(small)==81 and len(ten)==67,'census-size counts')
    return {'knots.tsv':table(rows),'improved.tsv':table([r for r in rows if r[-1]]),
            'exact.tsv':table(exact)}

def match(path,data):
    require(path.read_bytes()==data.encode('utf8'),'table mismatch '+path.name)

if __name__=='__main__':
    counts=check_gap()
    require(tuple(counts)==(141,224,18306),'gap traversal counts')
    print('gap',counts,flush=True)
    src=inputs()
    cert=certificates()
    require(set(cert)==set(src),'certificate list')
    rows=[]
    for k,x in src.items():
        try:rows.append(verify(k,x,cert[k]))
        except Exception:
            print('failed',k)
            raise
    for name,s in tables(rows).items():
        if sys.argv[1:]==['--emit']: (ROOT/name).write_bytes(s.encode('utf8'))
        else:match(ROOT/name,s)
    print('OK',len(rows))
