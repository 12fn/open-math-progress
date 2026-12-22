"""Geometry of all survivors at 0.0893 (orientable) and 0.0869 (all face maps)."""
import warnings; warnings.filterwarnings('ignore')
import regina, snappy, geometry as g
from flint import arb, acb, acb_mat
def load(log):
    seen={}
    for l in open(log):
        if l.startswith('SURV'):
            x=l.split(); G=[(int(a),tuple(map(int,b))) for a,b in (y.split(':') for y in x[4:])]
            T=regina.Triangulation3(); t=[T.newTetrahedron() for _ in range(len(G)//4)]
            for f,(u,p) in enumerate(G):
                if t[f//4].adjacentTetrahedron(f%4) is None: t[f//4].join(f%4,t[u],regina.Perm4(*p))
            seen.setdefault(T.isoSig(),T)
    return seen
if __name__=='__main__':
    sv=load('enumerate.log'); ms=[]
    for s,T in sorted(sv.items(),key=lambda x:x[1].size()):
        print(s,'\n n',T.size(),'valid',T.isValid(),'orientable',T.isOrientable(),'connected',T.isConnected(),'links',[(v.linkEulerChar(),v.isLinkOrientable()) for v in T.vertices()],'degrees',sorted(e.degree() for e in T.edges()),'H1',T.homology().str(), 'tets at deg5,deg7:',[len({x.tetrahedron().index() for x in e.embeddings()}) for e in T.edges() if e.degree() in(5,7)])
        M=snappy.Manifold(T.snapPea()) ; print(' snappy',M.volume(),M.solution_type(),M.cusp_info('topology') if 0 else [c['topology'] for c in M.cusp_info()])
        N=M if T.isOrientable() else M.orientation_cover(); k=1 if T.isOrientable() else 2
        v=g.geometry(N)/k; print(' V',v.str(30),' deficit',(T.size()*g.v3-v).str(25)); ms.append((T.size(),M))
    q=[M for n,M in ms if n==16]
    for i in range(len(q)):
        for j in range(i): print('16-tet pair isometric:',i,j,q[i].is_isometric_to(q[j]))
        C=q[i].canonical_retriangulation(); print(i,'symmetry group',q[i].symmetry_group(),'chern-simons',q[i].chern_simons(),q[i].identify())
