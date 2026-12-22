"""For every almost alternating diagram found that shares Jones and HOMFLY with a claimed negative:
identify the diagram's knot and compare hyperbolic volume, Kauffman polynomial, Alexander-module data."""
import sys,json,collections,re,itertools
sys.argv=['compare.py',sys.argv[1]]
src=open('compare.py').read()
exec(src[:src.index("print('  unresolved")])
import snappy
from fractions import Fraction
vol={};by=collections.defaultdict(list)
for k,c in bad: by[k].append(c)
def ident(pd):
    L=snappy.Link([list(x) for x in pd]);M=L.exterior();return M,L
def main():
    tot=collections.Counter()
    for k in sorted(by):
        p=[list(x) for x in json.loads(D[k]['pd_notation'])]
        M,_=ident(p);res=collections.Counter()
        for c in by[k]:
            q=medial({(a,b):m for a,b,m in c});N,L=ident(q)
            try: vd=abs(float(M.volume())-float(N.volume()))
            except Exception: vd=None
            iso=None
            try: iso=M.is_isometric_to(N)
            except Exception as e: iso='?'
            nm=[str(x) for x in N.identify() if re.match('K1?\d+[an]',str(x)) ]
            res[(tuple(nm),'vol',round(float(N.volume()),6),'isometric',iso)]+=1
        print(k,D[k]['turaev_genus'],'vol',round(float(M.volume()),6),M.solution_type())
        for r,n in res.items():print('    ',n,r)
main()
