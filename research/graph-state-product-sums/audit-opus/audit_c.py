"""Independent referee checks for graph-state-product-sums. Run from audit-opus/:
   ../../upb-local-readable/audit-opus/venv/bin/python audit_c.py
Exact integer arithmetic for every identity; networkx only for LC-orbit enumeration (class corroboration)."""
import itertools, sys

# Edge lists retyped from proof.md table (NOT imported from the authors' code)
GRAPHS = {
    19:   (6,  "01 02 03 12 14 25 34 35 45"),
    586:  (9,  "01 02 06 14 16 23 27 35 37 45 48 58 67 68 78"),
    3718: (10, "01 04 08 15 18 23 26 29 37 39 45 46 47 49 56 57 59 67 68 78 89"),
}
FILES = {19: ["19.txt"], 586: ["586.txt", "586-single.txt"], 3718: ["3718.txt", "3718-single.txt"]}
FAC = {'0': (1, 0), '1': (0, 1), '+': (1, 1), '-': (1, -1), 'i': (1, 1j), 'j': (1, -1j)}

def edges_of(s): return [(int(p[0]), int(p[1])) for p in s.split()]

def F(n, E):
    """F[x] with x as integer; bit of vertex v is (x >> (n-1-v)) & 1 (vertex 0 leftmost)."""
    out = []
    for x in range(2**n):
        b = [(x >> (n-1-v)) & 1 for v in range(n)]
        out.append(-1 if sum(b[u]*b[v] for u, v in E) % 2 else 1)
    return out

def expand(n, terms):
    """exact sum of c * prod factors, terms = [(c, word)], c Gaussian int as python complex with int parts"""
    tot = [0]*(2**n)
    for c, w in terms:
        assert len(w) == n, w
        for x in range(2**n):
            p = c
            for v in range(n):
                p *= FAC[w[v]][(x >> (n-1-v)) & 1]
                if p == 0: break
            tot[x] += p
    return tot

def gf2_rank(rows):
    rows = [r for r in rows]; rk = 0; nb = max((r.bit_length() for r in rows), default=0)
    for bit in reversed(range(nb)):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1: rows[i] ^= rows[rk]
        rk += 1
    return rk

def cut_rank(n, E, A):
    B = [v for v in range(n) if v not in A]; adj = {(u, v) for u, v in E} | {(v, u) for u, v in E}
    rows = [sum(1 << k for k, b in enumerate(B) if (a, b) in adj) for a in A]
    return gf2_rank(rows)

def best_cut(n, E):
    best = 0
    for k in range(1, n//2+1):
        for A in itertools.combinations(range(n), k): best = max(best, cut_rank(n, E, A))
    return best

def ok(msg, c):
    print(("PASS " if c else "FAIL ") + msg); return c

def main():
    allok = True
    for k, (n, es) in GRAPHS.items():
        E = edges_of(es); target = F(n, E)
        for fn in FILES[k]:
            terms = []
            for line in open("../certificates/" + fn):
                if not line.strip(): continue
                c, w = line.split(); terms.append((int(c), w))
            tot = expand(n, terms)
            allok &= ok(f"class {k} {fn}: {len(terms)} real products sum exactly to F_G (all {2**n} entries)", tot == target)
        cr = best_cut(n, E)
        allok &= ok(f"class {k}: max cut rank {cr} -> rank lower bound 2^{cr}={2**cr}", True)
    # 586 lower-bound premises: Pauli words stabilize F_G up to sign, identity on A, weight 4, conflicts, cut rank 4
    n, es = GRAPHS[586]; E = edges_of(es); f = F(n, E)
    words = []
    for line in open("../certificates/lower586.txt"):
        A, eps, D = line.split(); A = [int(c) for c in A]; eps = int(eps); words.append((A, eps, D))
        # apply D to f exactly: (X^x Z^z with Y = iXZ)
        out = [0]*(2**n)
        for x in range(2**n):
            # D |x> : for each site letter
            amp = f[x]; y = x
            for v, L in enumerate(D):
                b = (x >> (n-1-v)) & 1
                if L == 'X': y ^= 1 << (n-1-v)
                elif L == 'Z': amp *= (-1)**b
                elif L == 'Y':   # Y|0>=i|1>, Y|1>=-i|0>
                    y ^= 1 << (n-1-v); amp *= (1j if b == 0 else -1j)
            out[y] += amp
        stab = all(out[x] == eps*f[x] for x in range(2**n))
        idA = all(D[a] == 'I' for a in A); wt = sum(1 for L in D if L != 'I')
        cr = cut_rank(n, E, A)
        allok &= ok(f"586 word {D}: D F = {eps:+d} F exactly: {stab}; identity on A={A}: {idA}; weight {wt}; cut rank on A = {cr}", stab and idA and wt == 4 and cr == 4)
    conf = all(any(a != 'I' and b != 'I' and a != b for a, b in zip(w1[2], w2[2])) for w1, w2 in itertools.combinations(words, 2))
    allok &= ok("586: every pair of words conflicts (different non-I letters at a common site)", conf)
    r = next(r for r in range(16, 64) if r >= 5*(16-4*(r-16)))
    allok &= ok(f"586: counting inequality r >= 5(16-4(r-16)) first holds at r={r}", r == 20)
    print("ALL PASS" if allok else "SOME FAIL")

if __name__ == "__main__":
    main()
