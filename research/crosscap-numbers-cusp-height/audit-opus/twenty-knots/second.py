"""Second route, floating point. Exterior from Regina's own PD-code complement (no
Spherogram, no SnapPy peripheral curves). H from SnapPy's canonical-cell cusp
neighbourhood at its maximal size, with the meridian identified only as the shortest
slope; and from KnotInfo's published 2V/|m|. Also re-fills to test pi_1 = 1."""
import csv,json,sys
from multiprocessing import Pool
import regina, snappy
from database_knotinfo import link_list
ROWS={r['name']:r for r in link_list()[1:]}
def one(k):
    r=ROWS[k];pd=json.loads(r['pd_notation'])
    T=regina.Link.fromPD(pd).complement()
    M=snappy.Manifold(T.snapPea())
    for i in range(40):
        if M.solution_type()=='all tetrahedra positively oriented':break
        M.randomize()
    C=M.cusp_neighborhood();C.set_displacement(C.stopping_displacement())
    V=C.volume();m,l=C.translations()
    S=sorted((abs(a*m+b*l),a,b) for a in range(-6,7) for b in range(-6,7) if __import__('math').gcd(a,b)==1 and (a,b)>(0,0))
    H=2*V/S[0][0]
    a,b=S[0][1:]
    ok=False
    for i in range(80):
        N=M.copy()
        if i:N.randomize()
        N.dehn_fill((a,b))
        if N.fundamental_group().num_generators()==0:ok=True;break
        F=N.filled_triangulation()
        if F.fundamental_group().num_generators()==0:ok=True;break
    P=2*float(r['maximum_cusp_volume'])/float(r['meridian_length']) if r['maximum_cusp_volume'] else ''
    return k,H,S[0][0],S[1][0],ok,P
if __name__=='__main__':
    mine={}
    for f in ('ranges','known'):
        for r in csv.DictReader(open(f'my_{f}.csv')):mine[r['knot']]=float(r['lo'])
    names=list(mine)
    worst=worstP=0;gap=99;bad=[]
    with Pool(6) as p,open('second.csv','w') as f:
        w=csv.writer(f);w.writerow('knot H_regina shortest second fill_trivial H_knotinfo'.split())
        for r in p.imap_unordered(one,names,8):
            w.writerow(r);k=r[0]
            e=abs(r[1]-mine[k]);worst=max(worst,e);worstP=max(worstP,abs(r[5]-mine[k]))
            gap=min(gap,r[3]-r[2])
            if e>1e-7 or not r[4] or abs(r[5]-mine[k])>1e-6:bad.append((r,mine[k]))
    print(len(names),'max |H_regina-H_mine|',worst,'max |H_knotinfo-H_mine|',worstP,'min gap to 2nd shortest slope',gap)
    print(len(bad),bad[:12])
