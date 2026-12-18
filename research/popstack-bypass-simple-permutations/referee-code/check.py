"""Independent referee checks of proof.md lemmas, against the exhaustive machine
(machine.c output files sortN.txt / simpN.txt in this directory).

Letters: n d u a b l, P = l' (one pop), Q = l'' (two pops).
"""
import itertools, sys, os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def load(fn):
    p = os.path.join(HERE, fn)
    with open(p) as f:
        return [tuple(map(int, line.split())) for line in f if line.strip()]


# ---------------------------------------------------------------- canonical run
def canonical(pi):
    """Run proof.md's canonical run. Returns (ok, trace) where trace[t] is a dict
    with the state after time t+1 and the letter of pi[t]."""
    n = len(pi)
    o = 0
    A = []  # set as sorted list of consecutive ints
    B = []
    trace = []
    for x in pi:
        mode = (1 if A else 0) + (1 if B else 0)
        assert not (A and not B)
        if x == o + 1:
            o += 1
            mv = 'l'
        elif mode == 0:
            B = [x]; mv = 'n'
        elif mode == 1:
            if x == min(B) - 1:
                B = [x] + B; mv = 'b'
            elif x < min(B) - 1:
                A = [x]; mv = 'd'
            elif x > max(B):
                A = B; B = [x]; mv = 'u'
            else:
                raise AssertionError('impossible mode-1 entry')
        else:
            if x == min(A) - 1:
                A = [x] + A; mv = 'a'
            elif x == min(B) - 1:
                B = [x] + B; mv = 'b'
            else:
                return False, trace
        pops = 0
        while True:
            S = A if A else B
            if S and min(S) == o + 1:
                o = max(S)
                if A:
                    A = []
                else:
                    B = []
                pops += 1
            else:
                break
        if pops:
            assert mv == 'l', (pi, mv)
            mv = {1: 'P', 2: 'Q'}[pops]
        trace.append(dict(o=o, A=tuple(A), B=tuple(B), mv=mv, mode_before=mode))
    return True, trace


def word(pi):
    ok, tr = canonical(pi)
    assert ok
    return ''.join(s['mv'] for s in tr)


def is_simple(pi):
    n = len(pi)
    for p in range(n):
        mn = mx = pi[p]
        for q in range(p + 1, n):
            mn = min(mn, pi[q]); mx = max(mx, pi[q])
            if q - p + 1 < n and mx - mn == q - p:
                return False
    return True


# ----------------------------------------------------------------- Lemma 1.2
def check_lemma12(nmax):
    for n in range(1, nmax + 1):
        S = set(load(f'sort{n}.txt'))
        bad = 0
        for pi in itertools.permutations(range(1, n + 1)):
            ok, _ = canonical(pi)
            if ok != (pi in S):
                bad += 1
                if bad < 5:
                    print('  Lemma 1.2 MISMATCH', pi, ok)
        print(f'Lemma 1.2 n={n}: canonical==exhaustive on all {n}! perms, mismatches={bad}')


# ------------------------------------------------------- Theorem 2.1 (N0..N3)
def gaps_mode1(o, B, n):
    return list(range(o + 1, min(B))), list(range(max(B) + 1, n + 1))


def N_conditions(pi):
    n = len(pi)
    ok, tr = canonical(pi)
    assert ok
    N0 = any(not tr[t - 1]['A'] and not tr[t - 1]['B'] for t in range(1, n))
    N1 = any(abs(pi[i] - pi[i + 1]) == 1 for i in range(n - 1))
    pos1 = pi.index(1) + 1
    N2 = any(max(pi[:t]) - min(pi[:t]) == t - 1 for t in range(2, pos1))
    N3 = False
    for t in range(1, n):
        st = tr[t - 1]
        if not st['A'] and st['B']:
            G, H = gaps_mode1(st['o'], st['B'], n)
            if len(G) >= 2 and set(pi[t:t + len(G)]) == set(G):
                N3 = True
    return N0, N1, N2, N3


def S3(pi):
    """(S3): for every time t (1<=t<n) in mode 1 with |G|>=2, a u-move occurs
    after t and before the single stack B of time t is popped."""
    n = len(pi)
    ok, tr = canonical(pi)
    for t in range(1, n):
        st = tr[t - 1]
        if not st['A'] and st['B']:
            G, H = gaps_mode1(st['o'], st['B'], n)
            if len(G) < 2:
                continue
            Bt = set(st['B'])
            found = False
            for s in range(t, n):  # move of pi[s] = time s+1
                if tr[s]['mv'] == 'u':
                    found = True
                    break
                # B popped at time s+1 iff its elements are output
                if tr[s]['o'] >= max(Bt):
                    break
            if not found:
                return False
    return True


def check_thm21(nmax):
    for n in range(3, nmax + 1):
        bad = bad23 = 0
        for pi in load(f'sort{n}.txt'):
            N = N_conditions(pi)
            if is_simple(pi) == any(N):
                bad += 1
                if bad < 5:
                    print('  Thm2.1 MISMATCH', pi, N)
            if N[3] != (not S3(pi)):
                bad23 += 1
                if bad23 < 5:
                    print('  Lemma2.3 MISMATCH', pi)
        print(f'Thm 2.1 n={n}: mismatches={bad};  Lemma 2.3 mismatches={bad23}')


# ---------------------------------------------------------------- Lemma 2.2
def bond_pred(pi, i, tr):
    """proof.md's list for pair (w_i, w_{i+1}) (0-based i)."""
    a, b = tr[i]['mv'], tr[i + 1]['mv']
    m_b = tr[i + 1]['mode_before']
    pair = a + b
    if pair in ('ll', 'lP', 'lQ', 'aa', 'aP', 'aQ', 'bb', 'nb', 'nP', 'da', 'dP', 'ub'):
        return True
    if pair == 'bP' and tr[i]['mode_before'] == 1:
        return True
    if pair == 'nu':
        # u-move creating empty g1: g1 = (max A, min B) after u
        st = tr[i + 1]
        return max(st['A']) + 1 == min(st['B'])
    if pair == 'db':
        st = tr[i + 1]
        return max(st['A']) + 1 == min(st['B'])
    return False


def check_lemma22(nmax):
    for n in range(2, nmax + 1):
        bad = 0
        for pi in load(f'sort{n}.txt'):
            ok, tr = canonical(pi)
            for i in range(n - 1):
                if (abs(pi[i] - pi[i + 1]) == 1) != bond_pred(pi, i, tr):
                    bad += 1
                    if bad < 5:
                        print('  Lemma2.2 MISMATCH', pi, i, word(pi))
        print(f'Lemma 2.2 n={n}: mismatches={bad}')


# ---------------------------------------------------------------- Lemma 3.1
MODE = {  # letter -> {mode_before: mode_after}
    'n': {0: 1}, 'd': {1: 2}, 'u': {1: 2}, 'a': {2: 2}, 'b': {1: 1, 2: 2},
    'l': {0: 0, 1: 1, 2: 2}, 'P': {1: 0, 2: 1}, 'Q': {2: 0}}


def annotate(w):
    """modes and backward size annotation; None if not well formed."""
    modes = [0]
    for c in w:
        m = modes[-1]
        if m not in MODE[c]:
            return None
        modes.append(MODE[c][m])
    if modes[-1] != 0:
        return None
    n = len(w)
    sig = [None] * (n + 1)
    sig[n] = (0,)
    for t in range(n, 0, -1):
        c = w[t - 1]
        s = sig[t]
        mb = modes[t - 1]
        if c == 'n':
            G, H = s; p = (G + H + 1,)
        elif c in 'la' or (c == 'b' and mb == 1):
            p = (s[0] + 1,) + s[1:]
        elif c == 'P' and mb == 1:
            p = (1,) + s
        elif c == 'P' and mb == 2:
            p = (1,) + s
        elif c == 'Q':
            p = (1, 0) + s
        elif c == 'b':
            p = (s[0], s[1] + 1, s[2])
        elif c == 'd':
            p = (s[0] + s[1] + 1, s[2])
        elif c == 'u':
            p = (s[0], s[1] + s[2] + 1)
        sig[t - 1] = p
    return modes, sig


def valid_words(n):
    """well-formed words of length n satisfying (L3)."""
    out = []
    def rec(prefix, mode):
        if len(prefix) == n:
            if mode == 0:
                w = ''.join(prefix)
                r = annotate(w)
                modes, sig = r
                if all(sig[t][1] >= 1 for t in range(1, n + 1) if w[t - 1] == 'd'):
                    out.append(w)
            return
        rem = n - len(prefix)
        if mode > 0 and rem == 0:
            return
        for c, tbl in MODE.items():
            if mode in tbl:
                prefix.append(c); rec(prefix, tbl[mode]); prefix.pop()
    rec([], 0)
    return out


def check_lemma31(nmax):
    for n in range(1, nmax + 1):
        sp = load(f'sort{n}.txt')
        ws = [word(pi) for pi in sp]
        inj = len(set(ws)) == len(ws)
        V = valid_words(n)
        # gap sizes from annotation vs actual
        badsz = 0
        for pi, w in zip(sp, ws):
            modes, sig = annotate(w)
            ok, tr = canonical(pi)
            for t in range(1, n + 1):
                st = tr[t - 1]
                o, A, B = st['o'], st['A'], st['B']
                if not A and not B:
                    real = (n - o,)
                elif not A:
                    real = (min(B) - o - 1, n - max(B))
                else:
                    real = (min(A) - o - 1, min(B) - max(A) - 1, n - max(B))
                if real != sig[t]:
                    badsz += 1
        print(f'Lemma 3.1 n={n}: sortable={len(sp)} injective={inj} '
              f'valid_words={len(V)} equal_sets={set(V)==set(ws)} size_annotation_mismatch={badsz}')


# ----------------------------------------------------------- Theorem 3.2 / W_n
def smirnov(m):
    res = []
    for t in itertools.product('lab', repeat=m):
        if all(t[i] != t[i + 1] for i in range(m - 1)):
            res.append(''.join(t))
    return res


def W(n):
    """Generate W_n from the grammar of proof.md §3, by brute-force construction."""
    from functools import lru_cache
    C = {m: [v for v in smirnov(m) if v[0] != 'b' and v[-1] != 'b'] for m in range(1, n + 1)}
    C0 = {0: ['']}
    for m in range(1, n + 1):
        C0[m] = [v for v in smirnov(m) if v[0] != 'a' and v[-1] != 'b']

    def Ublocks(L):
        if L == 2:
            return ['uP']
        if L >= 4:
            return ['u' + v + 'bP' for v in C.get(L - 3, [])]
        return []

    def Dblocks(L):
        if L >= 3:
            return ['d' + v + 'bP' for v in C0.get(L - 3, [])]
        return []

    @lru_cache(None)
    def tenure(L, last):
        """tenure words of length L whose previous item is `last` (None, 'l', 'b', 'D')."""
        if L == 0:
            return ('',)
        res = []
        if last != 'l':
            res += ['l' + r for r in tenure(L - 1, 'l')]
        if last != 'b':
            res += ['b' + r for r in tenure(L - 1, 'b')]
        for k in range(3, L + 1):
            for D in Dblocks(k):
                res += [D + r for r in tenure(L - k, 'D')]
        return tuple(res)

    def finals(L):
        res = []
        res += [U + 'P' for U in Ublocks(L - 1)]
        if L == 2:
            res.append('uQ')
        if L >= 4:
            res += ['u' + v + 'bQ' for v in C.get(L - 3, [])]
        return res

    out = []
    # n T0 (U T)^* Phi
    def rest(L, first):
        """sequences U1 T1 ... U_{r-1} T_{r-1} Phi of total length L"""
        res = list(finals(L))
        for k in range(2, L):
            for U in Ublocks(k):
                for j in range(0, L - k):
                    for T in tenure(j, None):
                        for r in rest_m(L - k - j):
                            res.append(U + T + r)
        return res
    restc = {}
    def rest_m(L):
        if L not in restc:
            restc[L] = rest(L, False)
        return restc[L]
    for j in range(0, n):
        for T0 in tenure(j, None):
            if T0.startswith('b'):
                continue  # (i)
            for r in rest_m(n - 1 - j):
                w = 'n' + T0 + r
                if T0 == '' and r[0] == 'u' and (r == 'uQ' or is_exc(r)) and only_final(r):
                    continue  # (ii)
                out.append(w)
    return out


def only_final(r):
    # r is a single final block iff its only P/Q is the last letter, or it is U-block + P
    return r.count('P') + r.count('Q') == 1 or (r.endswith('PP') and r.count('P') + r.count('Q') == 2)


def is_exc(r):
    # u (ab)^j a b Q
    if not (r.startswith('u') and r.endswith('bQ')):
        return False
    mid = r[1:-2]
    return len(mid) % 2 == 1 and mid == ('ab' * (len(mid) // 2)) + 'a'


def check_thm32(nmax):
    for n in range(3, nmax + 1):
        sim = load(f'simp{n}.txt')
        ws = [word(pi) for pi in sim]
        Wl = W(n)
        Wn = set(Wl)
        print(f'Thm 3.2 n={n}: simple sortable={len(sim)} distinct words={len(set(ws))} '
              f'|W_n|={len(Wn)} derivations={len(Wl)} sets equal={set(ws)==Wn}')
        if set(ws) != Wn:
            print('   in words not W:', sorted(set(ws) - Wn)[:5])
            print('   in W not words:', sorted(Wn - set(ws))[:5])


# ------------------------------------------------------------ series checks
def series(num, den, N):
    """power series num/den, coefficient lists (ints), N terms"""
    out = []
    num = num + [0] * N
    for k in range(N):
        c = Fraction(num[k] - sum(den[i] * out[k - i] for i in range(1, min(k, len(den) - 1) + 1)), den[0])
        out.append(c)
    return out


def polymul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def check_series(N=60):
    fib = [0, 1]
    while len(fib) < 2 * N + 10:
        fib.append(fib[-1] + fib[-2])
    target = [0] * N
    for n in range(3, N):
        target[n] = fib[2 * n - 5] - (n % 2)
    # form 1: x^3(1-x)/(1-3x+x^2) - x^3 - x^5/(1-x^2)
    f1 = series([0, 0, 0, 1, -1], [1, -3, 1], N)
    f2 = series([0, 0, 0, 0, 0, 1], [1, 0, -1], N)
    form1 = [f1[k] - (1 if k == 3 else 0) - f2[k] for k in range(N)]
    # form 2: x^4(2-2x+x^2)/((1-x^2)(1-3x+x^2))
    form2 = series([0, 0, 0, 0, 2, -2, 1], polymul([1, 0, -1], [1, -3, 1]), N)
    print('series form1 == F_{2n-5}-[n odd] (n<60):', all(form1[k] == target[k] for k in range(3, N)))
    print('series form2 == F_{2n-5}-[n odd] (n<60):', all(form2[k] == target[k] for k in range(3, N)),
          ' (form2 coeffs n<3:', [form2[k] for k in range(3)], ')')
    # A374165 GF (paper eq. (2))
    sortable = series(polymul(polymul([1, -1], [1, -2]), [1, -4]), [1, -8, 20, -18, 3], 13)
    print('paper GF (2) coefficients:', [int(c) for c in sortable])
    return target


if __name__ == '__main__':
    which = sys.argv[1:] or ['all']
    nm = 9
    if 'all' in which or 'series' in which:
        check_series()
    if 'all' in which or 'l12' in which:
        check_lemma12(9)
    if 'all' in which or 't21' in which:
        check_thm21(10)
    if 'all' in which or 'l22' in which:
        check_lemma22(10)
    if 'all' in which or 'l31' in which:
        check_lemma31(9)
    if 'all' in which or 't32' in which:
        check_thm32(11)
