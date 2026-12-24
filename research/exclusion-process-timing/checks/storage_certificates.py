"""Theorems 11 and 12, needed by the proofs (exact, python-flint). Reads certificates/*.json. The chain is built here from its definition. x >= 0 (n variables), s = sum of x,
pi = stationary law at the rates r, J = current at r (entries), K = varying bonds, numbers c_b with sum_b c_b r_b = J, V a form of degree d. For every b in K, and for the sum over the
constant bonds with weights r_b, the program proves
    P_b(x) := c_b s^d - [b=0](e_0 x) s^(d-1) - DV(x).Q_b x  =  sum_mu x^mu y'G_mu y,   y_a = x_a - pi_a s (a < n-1), mu over the monomials of degree d-2, every G_mu positive definite.
By Lemma S this gives J_per <= J + sum_{b in K} c_b (mean a_b - r_b). The stored G are rounded; the exact remainder is expanded in y and s, must have no terms of degree 0 or 1 in y,
and is added to the G before the exact test of definiteness. So a small change of a stored G is repaired here, a change of V, c or r is not."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import json,itertools,os
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,Ordering
HERE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates')
def fr(t):
    a,_,b=t.partition('/');return fmpq(int(a),int(b or 1))
def tot(l,z):
    for a in l:z=z+a
    return z
def verify(name):
    Z=json.load(open(os.path.join(HERE,name+'.json')));cap=Z['capacities'];K=Z['varying'];r=[fr(t) for t in Z['rates']];J=fr(Z['J']);c=[fr(t) for t in Z['c']];d=Z['degree'];L=len(cap);o=fmpq(0)
    assert len(c)==len(r)==L+1 and min(r)>0 and K==sorted(set(K)) and 0<=K[0] and K[-1]<=L and tot([a*b for a,b in zip(c,r)],o)==J,'sum of c_b r_b is not J'
    states=list(itertools.product(*[range(q+1) for q in cap]));n=len(states);m=n-1;pos={s:i for i,s in enumerate(states)};moves=[[] for _ in r]
    for i,a in enumerate(states):
        for b in range(L+1):
            t=list(a)
            if b>0:
                if t[b-1]==0:continue
                t[b-1]-=1
            if b<L:
                if t[b]==cap[b]:continue
                t[b]+=1
            moves[b].append((i,pos[tuple(t)]))
    M=fmpq_mat(n,n)
    for b in range(L+1):
        for i,j in moves[b]:M[i,i]-=r[b];M[j,i]+=r[b]
    A=fmpq_mat(M)
    for j in range(n):M[m,j]=fmpq(1)
    rh=fmpq_mat(n,1);rh[m,0]=fmpq(1);p=M.solve(rh);assert all((A*p)[i,0]==0 for i in range(n));p=[p[i,0] for i in range(n)];assert min(p)>0 and tot(p,o)==1 and J==r[0]*tot([p[i] for i,_ in moves[0]],o)
    C=fmpq_mpoly_ctx.get(['x%d'%i for i in range(n)],Ordering.degrevlex);x=C.gens();zero=C.constant(0);s=tot(x,zero);ready=tot([x[i] for i,_ in moves[0]],zero)
    ex=lambda t:tuple(t.count(i) for i in range(n))
    V=C.from_dict({ex([int(z) for z in t.split(',')]):fr(v) for t,v in Z['V'].items() if v!='0'});assert all(sum(q)==d for q in V.to_dict());dV=[V.derivative(i) for i in range(n)]
    y=[x[a]-p[a]*s for a in range(m)];mus=list(itertools.combinations_with_replacement(range(n),d-2));tri=[(a,b) for a in range(m) for b in range(a,m)]
    sets=[[fmpq(int(a==b)) for a in range(L+1)] for b in K]+([[r[b] if b not in K else o for b in range(L+1)]] if len(K)<=L else [])
    raw=Z['G_times_2_36'];assert len(raw)==len(sets)*len(mus) and all(len(g)==len(tri) for g in raw);den=2**36
    mon=lambda u:C.from_dict({ex(list(u)):fmpq(1)})
    # x in terms of (y_0..y_{m-1}, s): variable names reused, last variable = s
    sub=[x[a]+p[a]*x[m] for a in range(m)]+[p[m]*x[m]-tot(x[:m],zero)];back=y+[s];cache={}
    def expand(e): # monomial y^.. s^.. of degree d-2 as polynomial in x
        if e not in cache:
            q=C.constant(1)
            for v,k in zip(back,e):
                if k:q=q*v**k
            cache[e]={tuple(map(int,a)):v for a,v in q.to_dict().items()}
        return cache[e]
    small=None;yy={(a,b):y[a]*y[b] for a,b in tri}
    for part,wt in enumerate(sets):
        vf=[zero]*n
        for b,w in enumerate(wt):
            if w!=0:
                for i,j in moves[b]:vf[i]=vf[i]-w*x[i];vf[j]=vf[j]+w*x[i]
        P=tot([a*b for a,b in zip(wt,c)],o)*s**d-wt[0]*ready*s**(d-1)-tot([a*b for a,b in zip(dV,vf)],zero)
        G={ex(list(u)):{ab:fmpq(g*(1 if ab[0]==ab[1] else 1),den) for ab,g in zip(tri,raw[part*len(mus)+i])} for i,u in enumerate(mus)}
        def total():
            D=zero
            for ab in tri: # collect over mu first
                f=C.from_dict({u:g[ab]*(1 if ab[0]==ab[1] else 2) for u,g in G.items() if g[ab]!=0});D=D+f*yy[ab]
            return D
        R=(P-total()).compose(*sub,ctx=C)
        for e,v in R.to_dict().items():
            e=[int(t) for t in e];f=[a for a in range(m) for _ in range(e[a])];assert len(f)>=2,'the identity leaves a term of degree 0 or 1 in y'
            a,b=f[0],f[1];e[a]-=1;e[b]-=1
            for u,w in expand(tuple(e)).items():G[u][a,b]+=v*w*(1 if a==b else fmpq(1,2))
        assert total()==P,'the identity'
        for g in G.values():
            T=[[g[min(a,b),max(a,b)] for b in range(m)] for a in range(m)]
            for a in range(m):
                assert T[a][a]>0,'a matrix G is not positive definite'
                small=T[a][a] if small is None or T[a][a]<small else small
                for b in range(a+1,m):
                    f=T[b][a]/T[a][a]
                    if f!=0:T[b]=[u-f*v for u,v in zip(T[b],T[a])]
    return cap,K,' '.join(Z['rates']),' '.join(Z['c']),d,J,int((small*10**6).p//(small*10**6).q)/1e6
# what the theorems say: file: (varying bonds, rates, slopes c_b). The last file but one is a test (two sites are settled by Theorem 3).
STATED={
    'three_sites_bond_1_a': ('1', '1 1 1 1', '1/14 3/28 3/28 1/14'),
    'three_sites_bond_1_b': ('1', '1 1/4 1 1', '114/5329 2640/5329 133/5329 42/5329'),
    'three_sites_bond_1_c': ('1', '1 4 1 1', '64/729 5/729 128/729 112/729'),
    'three_sites_bond_1_d': ('1', '1 1 2 3', '29880/165649 34020/165649 459/15059 568/165649'),
    'three_sites_bond_1_e': ('1', '2 1 1 1/2', '157/43681 204/3971 3744/43681 13312/43681'),
    'three_sites_bond_1_f': ('1', '3 1 2 1', '7480/900601 166788/900601 49761/900601 149688/900601'),
    'three_sites_bond_1_g': ('1', '4/5 1 2/7 1/4', '4284669125/1561227759081 10187551504/1561227759081 314610184000/1561227759081 391556194304/1561227759081'),
    'three_sites_bond_1_h': ('1', '1/4 1 2/5 1/10', '59618304/2863855225 443004/260350475 4026745/114554209 64560000/114554209'),
    'three_sites_bond_1_i': ('1', '1 1 1/2 2', '12416/294849 23200/294849 90640/294849 2429/294849'),
    'four_sites_bond_1': ('1', '1 1 1 1 1', '1/21 15/196 25/294 15/196 1/21'),
    'four_sites_bond_2': ('2', '1 1 1 1 1', '1/21 15/196 25/294 15/196 1/21'),
    'two_sites_all_bonds': ('0 1 2', '1 1 1', '3/25 4/25 3/25'),
    'three_sites_all_bonds': ('0 1 2 3', '1 1 1 1', '1/14 3/28 3/28 1/14'),
}
Q_BOUND=((2,3,3,2),28)   # Theorem 11: J_per <= (2 A_0 + 3 A_1 + 3 A_2 + 2 A_3)/28
if __name__=='__main__':
    files={f[:-5] for f in os.listdir(HERE) if f.endswith('.json')};assert files==set(STATED),'another set of certificates'
    for f,(k,r,c) in STATED.items():
        cap,K,rates,slopes,d,J,small=verify(f);print('verified: %d sites, varying %s, rates %s, J = %s, slopes %s, degree %d, smallest pivot above %.4f'%(len(cap),K,rates,J,slopes,d,small-5e-5),flush=True)
        assert set(cap)=={1} and ' '.join(map(str,K))==k and rates==r and slopes==c,'the certificate is for another statement'
    assert [fr(x) for x in STATED['three_sites_all_bonds'][2].split()]==[fmpq(a,Q_BOUND[1]) for a in Q_BOUND[0]],'the bound of Theorem 11'
    print('%d certificates'%len(STATED));print('CHECK PASSED')
