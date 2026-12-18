"""The canonical run of the machine (proof.md, Section 1) and the annotated word (Section 3).

State after t entries: o (the output is 1..o), lower stack A and upper stack B, each a pair
(min, max) of a set of consecutive values, or None.  mode = number of nonempty stacks; in mode 1 the
single stack is stored in B.  Moves: l (entry o+1, bypass), n (new stack, mode 0), b (push on B),
a (push on A), d (new stack below the single stack), u (new stack above the single stack).
Letters of the annotated word: n d u a b l l1 l2, where l1 / l2 is an l-move followed by 1 / 2 pops.
"""

def run(p):
    """Canonical run.  Returns the list of records, or None if the run gets stuck."""
    n = len(p); o = 0; A = None; B = None; out = []
    for i, x in enumerate(p):
        mode = (A is not None) + (B is not None)
        if x == o + 1:
            mv = 'l'; o += 1
        elif mode == 0:
            mv = 'n'; B = (x, x)
        elif mode == 1:
            if x == B[0] - 1: mv = 'b'; B = (x, B[1])
            elif x < B[0]: mv = 'd'; A = (x, x)
            else: mv = 'u'; A = B; B = (x, x)
        else:
            if x == A[0] - 1: mv = 'a'; A = (x, A[1])
            elif x == B[0] - 1: mv = 'b'; B = (x, B[1])
            else: return None
        pops = 0
        if A is not None and A[0] == o + 1: o = A[1]; A = None; pops += 1
        if A is None and B is not None and B[0] == o + 1: o = B[1]; B = None; pops += 1
        assert mv == 'l' or pops == 0
        mode2 = (A is not None) + (B is not None)
        out.append(dict(x=x, mv=mv, pops=pops, mode=mode, mode2=mode2, o=o, A=A, B=B,
                        letter=mv + (str(pops) if pops else ''), gaps=gaps(n, o, A, B)))
    return out

def gaps(n, o, A, B):
    """sizes of the gaps: mode 0: (T,), mode 1: (G,H), mode 2: (g0,g1,g2)"""
    if B is None: return (n - o,)
    if A is None: return (B[0] - 1 - o, n - B[1])
    return (A[0] - 1 - o, B[0] - 1 - A[1], n - B[1])

def word(p):
    r = run(p)
    return None if r is None else tuple(rec['letter'] for rec in r)

MODE = {  # letter -> {mode before: mode after}
    'n': {0: 1}, 'd': {1: 2}, 'u': {1: 2}, 'a': {2: 2}, 'b': {1: 1, 2: 2},
    'l': {0: 0, 1: 1, 2: 2}, 'l1': {1: 0, 2: 1}, 'l2': {2: 0}}

def modes(w):
    """mode sequence mu_0..mu_n of a word, or None if not well formed"""
    mu = [0]
    for c in w:
        if mu[-1] not in MODE[c]: return None
        mu.append(MODE[c][mu[-1]])
    return mu if mu[-1] == 0 else None

def sizes(w):
    """backward size annotation (Lemma 3.1): list s_0..s_n of gap-size tuples, or None"""
    mu = modes(w)
    if mu is None: return None
    n = len(w); s = [None] * (n + 1); s[n] = (0,)
    for t in range(n, 0, -1):
        c = w[t - 1]; m = mu[t - 1]; cur = s[t]
        if c == 'n': prev = (cur[0] + cur[1] + 1,)
        elif c == 'l': prev = (cur[0] + 1,) + cur[1:]
        elif c == 'l1': prev = (1, cur[0]) if m == 1 else (1, cur[0], cur[1])
        elif c == 'l2': prev = (1, 0, cur[0])
        elif c == 'a': prev = (cur[0] + 1, cur[1], cur[2])
        elif c == 'b': prev = (cur[0] + 1, cur[1]) if m == 1 else (cur[0], cur[1] + 1, cur[2])
        elif c == 'd': prev = (cur[0] + cur[1] + 1, cur[2])
        elif c == 'u': prev = (cur[0], cur[1] + cur[2] + 1)
        s[t - 1] = prev
    return s

def legal(w):
    """conditions (L1), (L3) of Lemma 3.1"""
    s = sizes(w)
    if s is None: return False
    mu = modes(w)
    for t in range(1, len(w)):
        if mu[t] >= 1 and s[t][0] < 1: return False           # (L1)
    for t in range(1, len(w) + 1):
        if w[t - 1] == 'd' and s[t][1] < 1: return False      # (L3)
    return True

def decode(w):
    """the permutation with annotated word w (construction in the proof of Lemma 3.1)"""
    s = sizes(w); o = 0; A = None; B = None; p = []
    for t, c in enumerate(w, 1):
        if c in ('l', 'l1', 'l2'):
            x = o + 1; o += 1
        elif c == 'n': x = o + s[t][0] + 1; B = (x, x)
        elif c == 'd': x = o + s[t][0] + 1; A = (x, x)
        elif c == 'u': x = B[1] + s[t][1] + 1; A = B; B = (x, x)
        elif c == 'a': x = A[0] - 1; A = (x, A[1])
        elif c == 'b': x = B[0] - 1; B = (x, B[1])
        if c in ('l1', 'l2'):
            if A is not None: o = A[1]; A = None
            else: o = B[1]; B = None
            if c == 'l2': o = B[1]; B = None
        p.append(x)
    return tuple(p)

def sortable(n):
    """all sortable permutations of size n, generated through the machine"""
    res = []
    def rec(p, o, A, B, used):
        if len(p) == n: res.append(tuple(p)); return
        mode = (A is not None) + (B is not None)
        if mode < 2: cands = [x for x in range(o + 1, n + 1) if not used[x]]
        else:
            cands = [o + 1]
            if A[0] - 1 > o + 1: cands.append(A[0] - 1)
            if B[0] - 1 > A[1]: cands.append(B[0] - 1)
        for x in cands:
            o2, A2, B2 = o, A, B
            if x == o + 1: o2 = o + 1
            elif mode == 0: B2 = (x, x)
            elif mode == 1:
                if x == B[0] - 1: B2 = (x, B[1])
                elif x < B[0]: A2 = (x, x)
                else: A2 = B; B2 = (x, x)
            else:
                if x == A[0] - 1: A2 = (x, A[1])
                else: B2 = (x, B[1])
            if A2 is not None and A2[0] == o2 + 1: o2 = A2[1]; A2 = None
            if A2 is None and B2 is not None and B2[0] == o2 + 1: o2 = B2[1]; B2 = None
            used[x] = True; p.append(x)
            rec(p, o2, A2, B2, used)
            p.pop(); used[x] = False
    rec([], 0, None, None, [False] * (n + 2))
    return res
