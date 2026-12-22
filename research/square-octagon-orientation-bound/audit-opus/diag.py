"""Reproduce the paper's Table 3/4 free-strip numbers: strips in the diagonal direction, L_y-1 rows of alternating squares/octagons."""
from patches import T10
def g(Ly,M):
    R=300; E=set()
    for u in range(M):
        for v in range(Ly-1):
            a,b=u-v,u+v
            if a%2==0: c=(2*a,2*b); ring=[(1,0),(0,1),(-1,0),(0,-1)]
            else: c=(2*a,2*b); ring=[(2,-1),(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2)]
            r=[(c[0]+x,c[1]+y) for x,y in ring]
            for p,q in zip(r,r[1:]+r[:1]): E.add((min(p,q),max(p,q)))
    vs=sorted({p for e in E for p in e},key=lambda p:(p[0]+p[1],p)); ix={p:i for i,p in enumerate(vs)}
    return len(vs),sorted(((min(ix[a],ix[b]),max(ix[a],ix[b])) for a,b in E),key=lambda e:(e[1],e[0]))
prev=None
for Ly in range(2,6):
    A=T10(*g(Ly,40)); B=T10(*g(Ly,42)); lam=B/A
    print(Ly,'lambda',lam,'rate %.8f'%lam**(1/(4*Ly)),'ratio^(1/4) %.8f'%(lam/prev)**.25 if prev else '',flush=True); prev=lam
