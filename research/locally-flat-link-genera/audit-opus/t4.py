from t3 import *
for n in ['L10a165{0,0,0}','L11n459{1,1,1}']:
    r=R[n];p=PD(r)
    print(n,{k:r.get(k) for k in ['topological_four_genus','smooth_four_genus','signature','nullity','determinant','arf_invariant','linking_matrix','components','rasmussen_s_invariant','braid_notation','quasi_positive_braid']})
    nb,w=J(r['braid_notation']);V=braidV(nb,w);print(p.signature(),inertia(sym(V)),len(V),'arf' ,p.fuse_arf(),gsum(V) if len(V)<17 else '')
    base=n.split('{')[0]
    print([(m,x['topological_four_genus'],x['smooth_four_genus'],x['signature'],x['nullity'],x['linking_matrix']) for m,x in R.items() if m.startswith(base+'{')])
