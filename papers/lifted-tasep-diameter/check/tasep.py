"""The lifted TASEP on a ring, breadth-first search, and the paths from the proof, executed step by step.

A state is (sites, pointer): the set of occupied sites of the ring {0, ..., L-1} and the site of the active particle.
Each path is a word in F (forward) and B (pullback). It is built by the class Walk with the labels of the paper
(x_{i+N} = x_i + L), and each step is carried out by `step`, which knows only the definition of the model."""
from collections import Counter, deque


def step(state, letter, L):
    """One step: advance if the next site is free, else hand over the pointer; then B gives it to the particle behind."""
    sites, p = state
    q = (p + 1) % L
    if q not in sites:
        sites = sites - {p} | {q}
    if letter == "B":
        q = (q - 1) % L
        while q not in sites:
            q = (q - 1) % L
    return sites, q


def distances(start, L):
    """Number of steps from start to every state (breadth-first search)."""
    dist, queue = {start: 0}, deque([start])
    while queue:
        s = queue.popleft()
        for letter in "FB":
            t = step(s, letter, L)
            if t not in dist:
                dist[t] = dist[s] + 1
                queue.append(t)
    return dist


class PlanError(Exception):
    pass


def need(condition, text):
    if not condition:
        raise PlanError(text)


class Walk:
    """The pointer is on a label (an integer, up to multiples of N). Every step is also done on the ring."""

    def __init__(self, x, a, L):
        self.w, self.N, self.L, self.p = list(x), len(x), L, a % len(x)
        self.state = (frozenset(v % L for v in x), x[self.p] % L)
        self.word, self.passes = "", 0

    def pos(self, i):
        return self.w[i % self.N] + i // self.N * self.L

    def do(self, letter):
        self.state = step(self.state, letter, self.L)
        self.word += letter
        need(self.state == (frozenset(v % self.L for v in self.w), self.w[self.p] % self.L), "ring and labels differ")

    def move(self, i, target, pull=False):
        """Label i moves to target; with pull the last step is a pullback, and then at least one step is needed."""
        need(self.p == i % self.N, "pointer is not on the label")
        need(target - self.pos(i) >= (1 if pull else 0), "label is too far")
        need(target < self.pos(i + 1), "no room")
        for k in range(self.pos(i) + 1, target + 1):
            self.w[i % self.N] += 1
            last = pull and k == target
            if last:
                self.p = (i - 1) % self.N
            self.do("B" if last else "F")

    def hand(self, i):
        """A pass from i to i+1."""
        need(self.p == i % self.N, "pointer is not on the label")
        need(self.pos(i + 1) == self.pos(i) + 1, "no contact")
        self.p = (i + 1) % self.N
        self.passes += 1
        self.do("F")

    def push(self, a, i):
        for o in range(a, i):
            self.move(o, self.pos(o + 1) - 1)
            self.hand(o)


# ---- the lemmas --------------------------------------------------------------------------------------------------------------

CUTS = True      # a planted error sets this to False


def block(w, y, f, l, a, b):
    """Block Lemma: labels f..l go to y, start on a, end on b (b = f - 1: leave downwards)."""
    if b == f - 1:
        w.push(a, l)
        for o in range(l, f - 1, -1):
            w.move(o, y(o), True)
        return
    while f < l:
        cut = [k for k in range(max(a, f + 1), b + 1) if y(k - 1) + 2 <= w.pos(k + 1)]
        if not (cut and (CUTS or b == l)):
            w.push(a, l)
            for o in range(l, f - 1, -1):
                w.move(o, y(o - 1) + 1 if f < o <= b else y(o), o > f)
            w.push(f, b)
            break
        k = cut[0]
        w.push(a, k)
        for o in range(k, f - 1, -1):
            w.move(o, y(o - 1) + 1 if o > f else y(o), o > f)
        w.push(f, k)
        f = a = k
    w.move(b, y(b))


def chain(w, y, p, e):
    """Chain Lemma: labels p..e go to y, start on p, end on e. Returns the size of T."""
    size, f = 0, p
    for l in range(p, e):
        if y(l) == w.pos(l + 1) - 1:
            block(w, y, f, l, f, l)
            w.hand(l)
            f, size = l + 1, size + 1
    block(w, y, f, e, f, e)
    return size


def turn(w, y, i, c):
    """Turn Lemma: every label o goes to y(o+1), start on i, end on c."""
    N = w.N
    w.move(i, y(i) + 1, True)
    for o in range(i - 1, i - N, -1):
        w.move(o, y(o) + 1 if o + N <= c else y(o + 1), True)
    w.move(i, y(i + 1))
    for o in range(i, c):
        w.hand(o)
        w.move(o + 1, y(o + 2))


# ---- the proof of the upper bound: which path for which pair ------------------------------------------------------------------

def connect(x, a, y0, b0, L):
    """The path of the proof from (x, pointer on x[a]) to (y0, pointer on y0[b0]). x, y0 are increasing tuples of sites.
    Returns (word, name of the case)."""
    N, H = len(x), L - len(x)
    F = N * H + 2 * N - 3
    X = lambda i: x[i % N] + i // N * L
    raw = lambda i: y0[i % N] + i // N * L
    s = next(s for s in range(-2 * N, 2 * N) if all(raw(i + s) >= x[i] for i in range(N)))
    y = lambda i: raw(i + s)
    d = [y(i) - x[i] for i in range(N)]
    J = [j for j in range(N) if y(j) < X(j + 1)]
    hole = lambda j: X(j + 1) - 1 - y(j) if j % N in J else 0
    m, z, G, sigma = len(J), d.count(0), sum(hole(j) for j in range(N)), (N - 1) * H - sum(d)
    nu = m - z
    end = lambda i: i if i % N in J else end(i + 1)          # last label of the block of i
    w = Walk(x, a, L)
    b = a + (b0 - s - a) % N                                 # target pointer label, a <= b < a + N

    def done(case, turns, P):
        need(w.state == (frozenset(v % L for v in y0), y0[b0] % L), "wrong end")
        need(len(w.word) == sum(d) + turns * L + w.passes and w.passes <= P, "wrong count")
        return w.word, case

    def direct():
        l = next(j for j in range(N) if d[j] and j in J)
        while l < a:
            l += N
        f = l
        while (f - 1) % N not in J:
            f -= 1
        bb = b
        while bb > f + N - 2:
            bb -= N
        while bb < f - 1:
            bb += N
        w.push(a, f)
        block(w, y, f, l, max(a, f), min(bb, l))
        w.push(l, bb)
        return l - a if bb == f - 1 else l - a + bb - f

    def three():                                             # N = 3, no static label, two blocks, b = a + 1
        if end(a) == a:
            w.move(a, y(a), True), w.move(a - 1, y(a - 1), True), w.move(a - 2, y(a - 2))
        else:
            w.push(a, b), w.move(b, y(b), True), w.move(a, y(a), True), w.move(a - 1, y(a - 1), True)
        return 1

    if m == 1:                                               # Case 1
        l = end(a)
        f = l - N + 1
        bb = f + (b - f) % N
        block(w, y, f, l, a, f - 1 if bb == l else bb)
        return done("1", 0, 2 * N - 3)
    t = (b - a - 1) % N
    c = a + t
    if G >= 1:                                               # Case 2
        i = next(i for i in range(a, a + N) if hole(i))
        if i > c:
            c += N
        if c - a <= N - 4 + sigma:
            w.push(a, i)
            turn(w, y, i, c)
            return done("2a" if t == c - a else "2b", 1, c - a)
        need(sum(1 for j in range(N) if hole(j)) == 1 and (t == c - a) <= (N == 3), "case distinction")
        shift = (a - i - 1) % N + 1 - a                      # now the wall is N and 1 <= a, b <= N
        A, B = a + shift, (b + shift - 1) % N + 1
        if t < c - a and (A, B) == (1, N):
            chain(w, y, a, b)
            return done("2c", 0, 2 * N - 2)
        if nu == 0:
            need(A <= B, "case distinction")
            w.push(a, a + B - A)
            return done("2d nu=0", 0, N - 1)
        if nu == 1:
            l = next(j for j in range(1, N + 1) if (j - shift) % N in J and d[(j - shift) % N])
            f = l
            while f > 1 and (f - 1 - shift) % N not in J:
                f -= 1
            if A <= l and B >= f - 1:
                return done("2d direct", 0, direct())
            need(N == 3, "case distinction")
            if t == 2:
                q, u, v = a, a - 2, a - 1                    # static label q, the block is {u, v}
                x0 = x[a]
                need(u % N == (l - 1 - shift) % N and X(u + N) == x0 + 2 and L >= 5, "case distinction")
                for lab, target in ((q, 1), (v, -1), (u, -2), (q, L - 3), (v, 0), (u, -1), (q, L - 2)):
                    w.move(lab, x0 + target, True)
                return done("2e two sweeps", 1, 0)
            need(L == 5 and t == 0 and [X(a + k) - x[a] for k in range(3)] == [0, 1, 3], "case distinction")
            for letter in "FBBFBFB":
                w.state = step(w.state, letter, L)
            need(w.state == (frozenset(v % L for v in y0), y0[b0] % L), "wrong end")
            return "FBBFBFB", "2e L=5"
        need(N == 3 and nu == 2 and z == 0 and b == a + 1, "case distinction")
        return done("2e short", 0, three())
    need(nu >= 1, "case distinction")                        # Case 3
    if nu == 1:
        return done("3a", 0, direct())
    if b == a + N - 1:
        b = a - 1
    loose = [k for k in range(a, b + 1) if y(k - 1) + 3 <= X(k + 1)]
    if not loose:
        w.push(a, b + 1)
        need(chain(w, y, b + 1, b + N) >= 1, "T is empty")
        return done("3b", 0, 3 * N - 4)
    if b - a <= N - 4 + sigma:
        k = loose[0]
        w.push(a, k)
        w.move(k, y(k - 1) + 2, True)
        turn(w, y, k - 1, b - 1)
        return done("3c", 1, b - a)
    need(N == 3 and nu == 2 and z == 0 and b == a + 1, "case distinction")
    return done("3d short", 0, three())


def is_AB(x, a, y, b, L):
    """Is this the pair (A, B): packed, pointer on the rear particle; packed just behind it, pointer on the second from the front?"""
    N = len(x)
    return ({(x[a] + i) % L for i in range(N)} == set(v % L for v in x)
            and {(x[a] - N + i) % L for i in range(N)} == set(v % L for v in y) and (y[b] - x[a] + 2) % L == 0)
