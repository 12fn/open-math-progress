#!/usr/bin/env python3
"""Checker 1 (independent of the search code; imports nothing from it).

Reads cert/cert_k{k}.json and verifies, straight from the definitions:
 (C1) for every n in [nmin, N0+a), nmin = 2k+1 (nmin = 4 if k = 1): W[n] has length n, entries in {0..4}^3, and the edge colouring of the
      finite graph GP(n,k)   u_i u_{i+1} -> W[n][i][0],  u_i v_i -> W[n][i][1],  v_i v_{i+k} -> W[n][i][2]
      is a star edge colouring: proper, and no path or cycle with 4 edges uses at most two colours.
      Paths/cycles are enumerated explicitly as vertex sequences in the finite graph.
 (C2) for N0 <= n < N0+a and 0 <= m < 8k:  W[n][m] == W[a][m mod a].
 (C3) [redundant end-to-end test of the gluing theorem] for every n in [N0, NMAX]: the glued word
      W[b] + W[a]*x  (b = N0 + (n-N0) mod a, x = (n-b)/a) is a star edge colouring of GP(n,k), checked as in (C1).
Usage: check1.py cert.json [NMAX]"""
import sys, json
def gp(n,k):
    """edge list of GP(n,k) with the index of the colour each edge takes from the word"""
    E={}
    for i in range(n):
        for (x,y,kind) in ((('u',i),('u',(i+1)%n),0),(('u',i),('v',i),1),(('v',i),('v',(i+k)%n),2)):
            e=frozenset((x,y))
            assert len(e)==2 and e not in E, "GP(n,k) not simple"
            E[e]=(i,kind)
    return E
def is_star(n,k,w):
    if len(w)!=n: return False
    for t in w:
        if len(t)!=3 or any(c not in (0,1,2,3,4) for c in t): return False
    E=gp(n,k)
    col={e:w[i][kind] for e,(i,kind) in E.items()}
    adj={}
    for e in E:
        x,y=tuple(e); adj.setdefault(x,[]).append(y); adj.setdefault(y,[]).append(x)
    if any(len(v)!=3 for v in adj.values()): return False
    # proper
    for x,ns in adj.items():
        cs=[col[frozenset((x,y))] for y in ns]
        if len(set(cs))!=len(cs): return False
    # paths v0 v1 v2 v3 v4 with v0..v3 distinct, v1..v4 distinct (v4 == v0 allowed: 4-cycle)
    for v0 in adj:
        for v1 in adj[v0]:
            for v2 in adj[v1]:
                if v2 in (v0,v1): continue
                for v3 in adj[v2]:
                    if v3 in (v0,v1,v2): continue
                    for v4 in adj[v3]:
                        if v4 in (v1,v2,v3): continue
                        cs=[col[frozenset(p)] for p in ((v0,v1),(v1,v2),(v2,v3),(v3,v4))]
                        if len(set(cs))<=2: return False
    return True
def check(cert,NMAX=0,verbose=True):
    k,a,N0,W=cert["k"],cert["a"],cert["N0"],{int(n):w for n,w in cert["W"].items()}
    if not (k>=1 and a>=(2*k+1 if k>1 else 4) and N0>=8*k and a<N0): return "bad parameters"
    nmin=2*k+1 if k>1 else 4   # GP(3,1) (the prism) is the known exception
    for n in range(nmin,N0+a):
        if n not in W: return f"missing n={n}"
        if not is_star(n,k,W[n]): return f"W[{n}] is not a star edge colouring of GP({n},{k})"
    for n in range(N0,N0+a):
        for m in range(8*k):
            if W[n][m]!=W[a][m%a]: return f"prefix condition fails n={n} m={m}"
    for n in range(N0,NMAX+1):
        b=N0+(n-N0)%a; x=(n-b)//a
        if not is_star(n,k,W[b]+W[a]*x): return f"glued word fails at n={n}"
    return "OK"
if __name__=="__main__":
    cert=json.load(open(sys.argv[1])); NMAX=int(sys.argv[2]) if len(sys.argv)>2 else 0
    r=check(cert,NMAX)
    print(f"check1 k={cert['k']} a={cert['a']} N0={cert['N0']} (C1,C2" + (f",C3 up to n={NMAX}" if NMAX else "") + f"): {r}")
    sys.exit(0 if r=="OK" else 1)
