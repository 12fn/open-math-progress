"""Own enumeration of the §7 grid for k=2 (N=H=8) and k=3 (N=H=3): g >= rho and gap vs bound."""
import itertools, numpy as np
from my_formula import ratio_operator, binom, conv
RHO={2:0.62690128124715,3:0.68523537308737}
def block_laws(k,N,H):
    comps=[(n,a/(n*H)) for n in range(1,N+1) for a in range(1,n*H)]
    cl=[binom(n,p,k) for n,p in comps]
    out=[]
    for s in range(k+1):
        base=np.zeros(k+1); base[min(s,k)]=1
        out.append(base)
        for r in range(1,k+1):
            for combo in itertools.combinations_with_replacement(range(len(cl)),r):
                L=base
                for c in combo: L=conv(L,cl[c],k)
                out.append(L)
    return out
for k,N,H in [(2,8,8),(3,3,3)]:
    BL=block_laws(k,N,H)
    # dedupe
    BL=list({tuple(np.round(L,15)):L for L in BL}.values())
    g=min(ratio_operator(list(ls),k)[0] for ls in itertools.product(BL,repeat=k-1))
    C=(3*k-1)*k*(k-1)
    print(f"k={k} N=H={N} laws/block={len(BL)} g={g:.10f} rho={RHO[k]:.10f} g-rho={g-RHO[k]:.3e} proven bound C(1/N+1/H)={C*(1/N+1/H):.3f}",flush=True)
