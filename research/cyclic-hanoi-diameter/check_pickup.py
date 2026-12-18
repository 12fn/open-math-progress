#!/usr/bin/env python3
"""Checks the pickup construction (Theorem 1 of proof.md) and Lemma 1 by direct simulation.

For p pegs, n disks: take a walk W from a perfect state f^n (a BFS-shortest walk to a target t, or a
random walk), take a state s with sigma_i = (s(i)-f) mod p <= x_i(W) for all i, delete the first
sigma_i moves of each disk i from W, and replay the remaining moves from s, asserting that every
move is legal and that the walk ends in t. Also asserts Lemma 1 along W.
usage: check_pickup.py [p n]   (default: a fixed battery). Exit code 0 iff all assertions hold."""
import sys, random, itertools, collections

def legal(state, i, p):
    c = state[i]
    return all(state[j] != c and state[j] != (c + 1) % p for j in range(i))

def all_moves(state, p):
    return [i for i in range(len(state)) if legal(state, i, p)]

def bfs_walk(src, dst, p):
    prev = {src: None}; q = collections.deque([src])
    while q:
        x = q.popleft()
        if x == dst: break
        for i in all_moves(x, p):
            y = x[:i] + ((x[i] + 1) % p,) + x[i+1:]
            if y not in prev: prev[y] = (x, i); q.append(y)
    w = []; x = dst
    while prev[x] is not None: x, i = prev[x]; w.append(i)
    return w[::-1]

def check_lemma1(f, n, p, walk):
    X = [0] * n; st = [f] * n
    for i in walk:
        assert legal(tuple(st), i, p)
        m = X[i]
        for j in range(i): assert X[j] >= min(m + 2, p), ("Lemma 1 fails", f, walk)
        X[i] += 1; st[i] = (st[i] + 1) % p
    return X, tuple(st)

def pickup(f, s, p, walk):
    """returns (#moves, end state) of the pruned walk replayed from s; asserts legality."""
    n = len(s); sigma = [(s[i] - f) % p for i in range(n)]
    seen = [0] * n; st = list(s); k = 0
    for i in walk:
        seen[i] += 1
        if seen[i] <= sigma[i]: continue
        assert legal(tuple(st), i, p), ("illegal move in pruned walk", f, s, walk)
        st[i] = (st[i] + 1) % p; k += 1
    return k, tuple(st), sigma

def run(p, n, rng, exhaustive):
    cnt = 0
    states = list(itertools.product(range(p), repeat=n))
    # (a) shortest walks from (c+1)^n to every t; every s is covered (Lemma 2)
    targets = states if exhaustive else rng.sample(states, min(len(states), 40))
    for t in targets:
        c = t[n - 1]; f = (c + 1) % p
        W = bfs_walk((f,) * n, t, p)
        X, end = check_lemma1(f, n, p, W); assert end == t
        assert all(x >= p - 1 for x in X), "Lemma 2 fails"
        srcs = states if exhaustive else rng.sample(states, min(len(states), 60))
        for s in srcs:
            k, e, sig = pickup(f, s, p, W)
            assert e == t and k == len(W) - sum(sig); cnt += 1
    # (b) random walks from arbitrary perfect states, all covered s
    for _ in range(300):
        f = rng.randrange(p); st = (f,) * n; W = []
        for _ in range(rng.randrange(1, 40 * n)):
            i = rng.choice(all_moves(st, p)); W.append(i)
            st = st[:i] + ((st[i] + 1) % p,) + st[i+1:]
        X, end = check_lemma1(f, n, p, W); assert end == st
        for s in (states if exhaustive else rng.sample(states, min(len(states), 60))):
            sig = [(s[i] - f) % p for i in range(n)]
            if all(sig[i] <= X[i] for i in range(n)):
                k, e, _ = pickup(f, s, p, W)
                assert e == st and k == len(W) - sum(sig); cnt += 1
    return cnt

if __name__ == "__main__":
    rng = random.Random(20261218)
    if len(sys.argv) == 3: battery = [(int(sys.argv[1]), int(sys.argv[2]), False)]
    else: battery = [(3,1,True),(3,2,True),(3,3,True),(3,4,True),(4,1,True),(4,2,True),(4,3,True),(4,4,True),
                     (5,2,True),(5,3,True),(6,2,True),(6,3,True),(4,6,False),(4,8,False),(5,5,False),(3,7,False),(7,3,False),(7,4,False)]
    for p, n, ex in battery:
        c = run(p, n, rng, ex)
        print(f"p={p} n={n} {'exhaustive' if ex else 'sampled'}: {c} pruned walks replayed, all legal, all end in t")
    print("ALL OK")
