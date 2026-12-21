"""Independent referee checker (audit-opus). Pure Python, exact arithmetic.
Run from audit-opus/:  python3 indep_check.py
Does not import or reuse the authors' verify.py.
"""
import json
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path

ROOT = Path('..')

def load_graphs():
    G = {'8': (5, {(i, (i + 1) % 5) if i < 4 else (0, 4) for i in range(5)})}
    for line in (ROOT / 'graphs.txt').read_text().splitlines():
        n, name, iv, *tok = line.split()
        G[name] = (int(n), {(int(t[0]), int(t[1])) for t in tok})
    return G

def amp(n, E):
    # T[x] = (-1)^{sum_{ij in E} x_i x_j}, x as tuple, site 0 first
    return {x: (-1) ** sum(x[i] * x[j] for i, j in E) for x in product((0, 1), repeat=n)}

def rank(M):
    M = [[Fraction(v) for v in row] for row in M]
    r = 0
    cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def flat_rank(T, n, S):
    S = list(S); C = [i for i in range(n) if i not in S]
    rows = {}
    for x, v in T.items():
        rows.setdefault(tuple(x[i] for i in S), {})[tuple(x[i] for i in C)] = v
    keys = sorted(rows)
    ck = sorted(next(iter(rows.values())))
    return rank([[rows[k].get(c, 0) for c in ck] for k in keys])

# --- Pauli action on amplitude dictionaries with Gaussian-integer values (re,im)
def apply_word(T, P):
    out = {}
    for x, v in T.items():
        y = list(x); c = (v, 0)
        for i, a in enumerate(P):
            if a == 'X':
                y[i] ^= 1
            elif a == 'Z':
                if x[i]: c = (-c[0], -c[1])
            elif a == 'Y':  # Y|0>=i|1>, Y|1>=-i|0>
                y[i] ^= 1
                c = (-c[1], c[0]) if x[i] == 0 else (c[1], -c[0])
        out[tuple(y)] = c
    return out

def eigen_sign(T, P):
    """Return +1/-1 if T is an eigenvector of word P (with real eigenvalue), else None."""
    Q = apply_word(T, P)
    ratios = set()
    for x, v in T.items():
        a = Q[x]
        if a[1] != 0: return None
        ratios.add(Fraction(a[0], v))
    return ratios.pop() if len(ratios) == 1 else None

def stabilizer_words(n, E):
    """All 2^n stabilizer words via binary representation: X part x, Z part Gamma x."""
    adj = [[0] * n for _ in range(n)]
    for i, j in E: adj[i][j] = adj[j][i] = 1
    W = []
    for x in product((0, 1), repeat=n):
        z = [sum(adj[i][j] * x[j] for j in range(n)) % 2 for i in range(n)]
        W.append(''.join('IXZY'[x[i] + 2 * z[i]] for i in range(n)))
    return W

def conflict(P, Q):
    return any(a != b and a != 'I' and b != 'I' for a, b in zip(P, Q))

def mulc(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

def check_upper(n, T, terms):
    ratio = None
    for x, s in T.items():
        tot = (0, 0)
        for line in terms:
            z = (1, 0)
            for i in range(n):
                z = mulc(z, tuple(line[i][x[i]]))
            tot = (tot[0] + z[0], tot[1] + z[1])
        val = (tot[0] * s, tot[1] * s)
        if ratio is None:
            ratio = val
        elif val != ratio:
            return False
    return ratio != (0, 0)

def main():
    G = load_graphs()
    prods = json.loads((ROOT / 'products.json').read_text())
    cuts = json.loads((ROOT / 'cuts.json').read_text())
    report = []
    small = ['8', '39', '40', '41', '42', '44', '45']
    # 1. connectivity, upper bounds
    for k in small:
        n, E = G[k]
        T = amp(n, E)
        ok = check_upper(n, T, prods[k])
        report.append(f'upper {k}: n={n} terms={len(prods[k])} exact={ok}')
    # 2. cut certificates for small rows: independent re-derivation
    for k in small:
        n, E = G[k]; T = amp(n, E); m = n // 2; R = 2 ** m
        words = set(stabilizer_words(n, E))
        c = cuts[k]; v = c['v']
        avail = {}
        for axis, grp in c['groups'].items():
            for P, S in grp:
                A = [i for i in S if i != v]; B = [i for i in range(n) if i not in S]
                assert len(A) == m and len(B) == m, (k, P, S)
                fa, fb = flat_rank(T, n, A), flat_rank(T, n, B)
                inS = all(P[i] == 'I' for i in B)
                st = P in words
                es = eigen_sign(T, P)
                # partner on cB: unique nonidentity stabilizer supported on cB
                partners = [w for w in words if w != 'I' * n and all(w[i] == 'I' for i in A)]
                okp = len(partners) == 1 and partners[0][v] == axis and any(partners[0][i] != 'I' for i in B)
                avail.setdefault(axis, []).append(P)
                report.append(f'cut {k} v={v} {axis} {P} A={A}: rkA={fa} rkB={fb} (R={R}) supp_ok={inS} '
                              f'stab={st} eig={es} activeA={any(P[i]!="I" for i in A)} partner={partners} partner_ok={okp}')
        h = sum(1 for ax, ws in avail.items() if any(conflict(a, b) for a in ws for b in ws))
        def need(r):
            q = 3 * R // 2 - r
            return sum(2 * (q + (1 if any(conflict(a, b) for a in ws for b in ws) else 0)) for ws in avail.values())
        lb = next(r for r in range(0, 3 * R // 2 + 1) if need(r) <= r)
        report.append(f'cutbound {k}: axes={sorted(avail)} conflicting_axes={h} slice-count lower bound={lb} (claimed {c["lower"]})')
    # 3. heptagon words
    hept = json.loads((ROOT / 'heptagon.json').read_text())
    n, E = G['40']; T = amp(n, E); words = set(stabilizer_words(n, E))
    # confirm 40 is the 7-cycle up to relabelling: 2-regular connected
    deg = [sum(i in e for e in E) for i in range(7)]
    report.append(f'40 degrees {deg}')
    for S, P, Q in hept:
        A = [i for i in S if i != 0]; B = [i for i in range(7) if i not in S]
        okP = P in words and all(P[i] == 'I' for i in B)
        okQ = Q in words and all(Q[i] == 'I' for i in A)
        report.append(f'hept S={S} {P} {Q}: P_ok={okP} Q_ok={okQ} rkA={flat_rank(T,7,A)} rkB={flat_rank(T,7,B)} same_axis={P[0]==Q[0]}')
    # check relabelling claim: is 40's labelled graph the cycle 0-1-..-6? (proof orders sites cyclically)
    report.append(f'40 edges {sorted(E)}')
    for line in report: print(line)

if __name__ == '__main__':
    main()

def heptagon_cycle():
    E = {(i, (i + 1) % 7) if i < 6 else (0, 6) for i in range(7)}
    T = amp(7, E); words = set(stabilizer_words(7, E))
    hept = json.loads((ROOT / 'heptagon.json').read_text())
    for S, P, Q in hept:
        A = [i for i in S if i != 0]; B = [i for i in range(7) if i not in S]
        partners = [w for w in words if w != 'I' * 7 and all(w[i] == 'I' for i in A)]
        onA = [w for w in words if w != 'I' * 7 and all(w[i] == 'I' for i in B)]
        print(f'hept(cycle) S={S} {P} {Q}: P_stab={P in words} P_supp={all(P[i]=="I" for i in B)} '
              f'Q_stab={Q in words} Q_supp={all(Q[i]=="I" for i in A)} rkA={flat_rank(T,7,A)} rkB={flat_rank(T,7,B)} '
              f'unique_on_cA={onA} unique_on_cB={partners}')
    # is graph 40 isomorphic to C7? find relabeling
    n, E40 = load_graphs()['40']
    from itertools import permutations
    iso = next(p for p in permutations(range(7)) if {tuple(sorted((p[a], p[b]))) for a, b in E40} == {tuple(sorted(e)) for e in E})
    print('graph 40 -> C7 relabelling', iso)

if __name__ == '__main__':
    heptagon_cycle()
