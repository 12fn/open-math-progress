"""The 14 last candidates for 12n_749: what are they, and why does collision.py say HOMFLY disagrees?"""
import json,sys,os,itertools,regina as R,snappy,networkx as nx
from own_moves import *
src=open('compare.py').read();exec(src[src.index('def medial(E)'):src.index('C=collections')]);mine=medial
D=json.load(open('own_rows.json'));os.chdir('../..');sys.path.insert(0,'.')
from medial import medial as his,parse
W=json.load(open('planes.json'))
K=R.Link.fromPD(json.loads(D['12n_749']['pd_notation']))
def eq(A):
    M=R.Link(A);M.reflect();return any(x.jones()==K.jones() for x in(A,M)),any(x.homflyAZ()==K.homflyAZ() for x in(A,M))
for v in(7,8):
    for l in open('b%d'%v):
        k,r,E=parse(v,l)
        if not k.startswith('12n_749'):continue
        pd=his(v,E,W[str(v)+'-'+l.split()[2]]);a=[pd[i:i+4] for i in range(0,len(pd),4)];a[0]=a[0][1:]+a[0][:1]
        raw=R.Link.fromPD(a)
        fixed=R.Link.fromPD([list(x) for x in trace(glue(a),(0,0))])      # same crossings, arcs renumbered along the knot
        F=dict(E);F.pop((0,1));m=mine(F);S=snappy.Link([list(x) for x in m]);S.simplify('global')
        ok=alternating([tuple(x+1 for x in y) for y in S.PD_code()]) if len(S.crossings)==7 else None
        print('author PD as passed (Jones,HOMFLY agree)',eq(raw),'relabelled',eq(fixed),'mine',eq(R.Link.fromPD([list(x) for x in m])),'simplifies to',len(S.crossings),'crossings; determinant',S.exterior().alexander_polynomial() if 0 else '',S.exterior().fundamental_group())
def F(vec,a,z,M=2**64):
    ia=pow(a,-1,M);iz=pow(z,-1,M);p=lambda b,i,e:pow(b if e>=0 else i,abs(e),M);t=0
    for n,row in enumerate(vec[2:],vec[0]):
        for i,c in enumerate(row[2:]):t+=c*p(a,ia,row[0]+i)*p(z,iz,n)
    return t%M
for k in('7_1','12n_749'):
    vec=json.loads(D[k]['kauffman_polynomial_vector']);print(k,'Kauffman polynomial from KnotInfo at (3^±1,5)',sorted((F(vec,3,5),F(vec,pow(3,-1,2**64),5))),'Q(3)',F(vec,1,3))
