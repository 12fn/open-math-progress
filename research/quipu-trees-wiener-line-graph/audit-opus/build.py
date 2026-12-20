"""Audit builder: constructs the proof.md §2 trees from the recipe as written.
Usage: python3 build.py D h mode outfile   (mode: small | literal)
Writes an edge list. Search for parameters uses eq.(3) only to pick K; the
actual equality is verified separately by bfs2 on the literal L(L(T))."""
import sys
from math import comb, isqrt
from pathlib import Path

def four_squares(n):
    # brute force, returns (a,b,c,d) with sum of squares n
    sq = {}
    for a in range(isqrt(n)+1):
        for b in range(a, isqrt(n-a*a)+1):
            sq.setdefault(a*a+b*b, (a,b))
    for s,(a,b) in sq.items():
        if n-s in sq:
            c,d = sq[n-s]; assert a*a+b*b+c*c+d*d == n; return (a,b,c,d)
    raise ValueError

def setup(D):
    k = D-2; m = comb(k,2)+1; t = m-k
    nsites = t+3            # sites 0..t+2
    a = t+2
    cords_at = [0]*nsites
    for s in range(1, t+2): cords_at[s] = 1
    cords_at[3] = k
    assert sum(cords_at) == m
    deg = [ (1 if s in (0,nsites-1) else 2) + cords_at[s] for s in range(nsites)]
    r = [comb(d-1,2) for d in deg]
    R = sum(r)
    tauP = [sum(abs(u-v) for v in range(nsites)) for u in range(nsites)]
    c = sum(r[u]*tauP[u] for u in range(nsites)) + sum(r[u]*r[v]*(v-u) for u in range(nsites) for v in range(u+1,nsites)) + R*(R-1)
    sites = [1,2] + [3]*k + [s for s in range(4, t+2)]
    assert len(sites) == m
    w = [sum(r[u]*abs(u-s) for u in range(nsites)) for s in sites]
    return dict(k=k,m=m,t=t,a=a,nsites=nsites,deg=deg,r=r,R=R,c=c,sites=sites,w=w)

def F3(S, L):
    R=S['R']
    return S['c'] + sum(wj*l + R*comb(l+1,2) for wj,l in zip(S['w'],L)) - (S['a']+sum(L))**2

def choose(D, h, mode, M=0):
    S = setup(D); R,m = S['R'],S['m']
    assert R == 2*m-1
    x = m*(S['c']-S['a']**2) if mode=='literal' else None
    if mode=='small':
        x = (m*(S['c']-S['a']**2)) % R
        if 2*x > R: x -= R
    while True:
        H = 2*R*h
        L = [H]*m; L[0] += x; L[1] -= x
        F0 = F3(S, L)
        if F0 % R == 0 and F0 <= 0:
            K = -F0//R
            if H > M+abs(x) and K < (H-M)**2:
                break
        h += 1
    p = four_squares(K)
    for i,pi in enumerate(p):
        L[2+2*i] += pi; L[3+2*i] -= pi
    assert F3(S, L) == 0
    assert min(L) > M
    return S, L, dict(H=H,h=h,x=x,K=K,p=p)

def edges(S, L):
    n = S['nsites']; E = [(i,i+1) for i in range(n-1)]; nxt = n
    for s,l in zip(S['sites'], L):
        prev = s
        for _ in range(l):
            E.append((prev,nxt)); prev = nxt; nxt += 1
    return nxt, E

if __name__ == '__main__':
    D,h,mode,out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    M = int(sys.argv[5]) if len(sys.argv)>5 else 0
    S,L,info = choose(D,h,mode,M)
    N,E = edges(S,L)
    with open(Path(__file__).parent/out,'w') as f:
        f.write(f"{N}\n"); f.writelines(f"{u} {v}\n" for u,v in E)
    print(f"D={D} mode={mode} m={S['m']} R={S['R']} c-a^2={S['c']-S['a']**2} {info} N={N} minL={min(L)} maxL={max(L)}")
