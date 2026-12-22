"""10_32 and 12n_783: exterior, upper triangulation and deficit from scratch."""
import warnings; warnings.filterwarnings('ignore')
import snappy, geometry as g
from flint import arb
from database_knotinfo import link_list
db={r['name']:r for r in link_list()}
for k,s,n in [('10_32','nLLLwAAzQkcedghggjlkmmlmiibtjgohigimpv',12),('12n_783','tLLvLvMAPMPMQkcehjmijpmlqoprroqsssiiighbbiativjaajpeoo',18)]:
    M=snappy.Manifold(s); E=snappy.Link(eval(db[k]['pd_notation'].replace(';',','))).exterior()
    v=g.geometry(M); d=n*g.v3-v
    print(k,'isometric',M.is_isometric_to(E),'V',v.str(20),'deficit',d.str(15),'in (d*,0.0892)',bool(d>arb('0.0881669882') and d<arb('0.0892')),'lower',n+1,'upper',M.num_tetrahedra())
