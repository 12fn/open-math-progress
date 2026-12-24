"""Proposition 16, the bounds for L >= 5 (0.32 %) and L >= 6 (0.38 %), rigorous (400-bit ball arithmetic of python-flint). Schedules in pulses.json: {sites: [[bond, mass in millionths], ...]}.
A pulse of mass m on bond k lets it ring at least once with probability 1-exp(-m). The averaged current is the stationary current at the total masses of the bonds."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import json,os
from itertools import product
from flint import arb,arb_mat,ctx
ctx.prec=400
def states(L): return list(product((0,1),repeat=L))
def move(s,b):
    """result of bond b firing from state s, or None"""
    L=len(s); s=list(s)
    if b==0:
        if s[0]: return None
        s[0]=1
    elif b==L:
        if not s[L-1]: return None
        s[L-1]=0
    else:
        if not(s[b-1]==1 and s[b]==0): return None
        s[b-1]=0; s[b]=1
    return tuple(s)
def gens(L):
    """Q[b][to][from], e[b][state]"""
    S=states(L); ix={s:i for i,s in enumerate(S)}; n=len(S)
    Q=[];E=[]
    for b in range(L+1):
        M=[[0]*n for _ in range(n)]; ev=[0]*n
        for s in S:
            t=move(s,b)
            if t is not None:
                M[ix[s]][ix[s]]-=1; M[ix[t]][ix[s]]+=1; ev[ix[s]]=1
        Q.append(M);E.append(ev)
    return S,Q,E
# the gain, cut off after ten decimals
PRINTED={4:'0.0022553830',5:'0.0032630691',6:'0.0038254183',7:'0.0038840178'}
def gain(L,pr):
    S,Q,E=gens(L); n=len(S); ix={s:i for i,s in enumerate(S)}
    mv=[[(ix[s],ix[move(s,b)]) for s in S if move(s,b) is not None] for b in range(L+1)]
    rows=[[arb(int(i==j)) for j in range(n)] for i in range(n)]; cnt=[[arb(0)]*n for _ in range(L+1)]
    for b,m in pr:
        assert isinstance(m,int) and m>0,'a mass is not a positive whole number'; u=1-(-arb(m)/10**6).exp()
        for i,j in mv[b]:
            d=[u*x for x in rows[i]]; rows[i]=[x-y for x,y in zip(rows[i],d)]; rows[j]=[x+y for x,y in zip(rows[j],d)]; cnt[b]=[x+y for x,y in zip(cnt[b],d)]
    def st(M): return arb_mat(M[:-1]+[[arb(1)]*n]).solve(arb_mat([[0]]*(n-1)+[[1]]))
    x=st([[rows[i][j]-int(i==j) for j in range(n)] for i in range(n)]); N=[sum((c[j]*x[j,0] for j in range(n)),arb(0)) for c in cnt]
    assert all(N[0].overlaps(z) for z in N),'the bonds carry different numbers'
    M=[arb(sum(m for b,m in pr if b==k))/10**6 for k in range(L+1)]
    p=st([[sum((M[b]*Q[b][i][j] for b in range(L+1) if Q[b][i][j]),arb(0)) for j in range(n)] for i in range(n)]); J=M[0]*sum((p[j,0]*E[0][j] for j in range(n)),arb(0))
    return N[0]/J-1
if __name__=='__main__':
    D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'pulses.json')));assert sorted(map(int,D))==[4,5,6,7],'numbers of sites'
    for Ls,pr in D.items():
        L=int(Ls);g=gain(L,pr);print('%d sites, %d pulses: gain %s, cut off %s %%'%(L,len(pr),PRINTED[L],'%.3f'%(int(PRINTED[L][2:])//10**5/1e3)),flush=True)
        assert g>arb(PRINTED[L]) and g<arb(PRINTED[L])+arb(10)**-10,'the printed gain of a pulse schedule'
    print('CHECK PASSED')
