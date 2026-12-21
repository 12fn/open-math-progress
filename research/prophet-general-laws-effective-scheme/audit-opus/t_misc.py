"""T4 shortening (own impl of §2), T6 Bernoulli splitting k=3 / k=4 negative control."""
from mydp import *
rng = random.Random(5)

def cut(lst, R):
    S = sum(sum(p for x, p in l if x > 0) for l in lst)
    if S <= R: return lst, None
    vals = sorted({x for l in lst for x, p in l if x > 0}, reverse=True)
    above = F(0)
    for t in vals:
        at = sum(p for l in lst for x, p in l if x == t)
        if above + at >= R: break
        above += at
    assert above <= R <= above+at
    c = (R-above)/at
    out = []
    for l in lst:
        m = {}
        for x, p in l:
            if x > t: m[x] = m.get(x, 0)+p
            elif x == t: m[x] = m.get(x, 0)+p*c; m[F(0)] = m.get(F(0), 0)+p*(1-c)
            else: m[F(0)] = m.get(F(0), 0)+p
        out.append(norm(list(m.items())))
    assert sum(sum(p for x, p in l if x > 0) for l in out) == R
    return out, t

def blocks(lst, delta):
    ps = [sum(p for x, p in l if x > 0) for l in lst]
    bl = []; cur = []; cm = F(0)
    for i, p in enumerate(ps):
        if p > delta:
            if cur: bl.append(cur); cur = []; cm = 0
            bl.append([i]); continue
        if cm + p > delta: bl.append(cur); cur = []; cm = 0
        cur.append(i); cm += p
    if cur: bl.append(cur)
    Z = []
    for b in bl:
        m = {}; surv = F(1)
        for i in b:
            for x, p in lst[i]:
                if x > 0: m[x] = m.get(x, 0)+surv*p
            surv *= 1-ps[i]
        m[F(0)] = m.get(F(0), 0)+surv
        Z.append(norm(list(m.items())))
    mass = [sum(ps[i] for i in b) for b in bl]
    assert all(x+y > delta for x, y in zip(mass, mass[1:]))
    return Z

def params(k, e):
    m = 0
    while F(1, 2**m) > e/8: m += 1
    R = 2*(k+m); d = e/4; B = (2*R*4*1)//1
    B = int((2*R)/d)+1
    return m, R, d, B

def rowlist(k, rows):
    a = [F(1)]+[F(0)]*(k-1); U = []; As = []
    for q in rows:
        q = [F(0)]+list(q)+[F(1)]
        As.append(tuple(a))
        U.append(norm([(a[l], q[l+1]-q[l]) for l in range(k)]))
        a = [F(1)]+[a[j]+q[j]*(a[j-1]-a[j]) for j in range(1, k)]
    return U[::-1], As[::-1], a
if __name__ == "__main__":
    worst = 0; ncut = 0
    for trial in range(40):
        k = rng.choice([1, 2, 3]); e = rng.choice([F(1), F(1, 2), F(3, 4)])
        m, R, d, B = params(k, e)
        h = rng.randint(R+3, 2*R) if rng.random() < .7 else rng.randint(4, 12)
        lst = []
        for _ in range(h):
            if rng.random() < 0.8:
                p = F(rng.randint(6, 10), 10)
            else:
                p = F(rng.randint(1, 8), 100)
            v1, v2 = rng.sample([1, 2, 3, 5, 8, 40], 2)
            q = F(rng.randint(1, 3), 4)
            lst.append(norm([(0, 1-p), (v1, p*q), (v2, p*(1-q))]))
        P = prophet_state(k, lst); V = online(k, lst)[k]
        Y, t = cut(lst, R); ncut += t is not None
        Py = prophet_state(k, Y); Vy = online(k, Y)[k]
        Z = blocks(Y, d); Pz = prophet_state(k, Z); Vz = online(k, Z)[k]
        assert len(Z) <= B
        assert Vz <= Vy <= V and Pz <= Py <= P
        assert Py >= (1-e/8)*P, "cut loss"
        assert Pz >= (1-d)*Py, "collision"
        gap = Vz/Pz - V/P
        assert gap <= 3*e/8
        worst = max(worst, float(gap/(3*e/8)))
    print("T4 shortening: 40 lists,", ncut, "cut; max gap/(3eps/8) =", round(worst, 4))
    
    J = 9; T = norm([(J, F(1, J)), (0, 1-F(1, J))])
    for trial in range(30):
        n = rng.randint(1, 4)
        rows = [tuple(sorted(F(rng.randint(0, 6), 6) for _ in range(2))) for _ in range(n)]
        U, As, a = rowlist(3, rows)
        rowsc = rows[::-1]
        B = []
        for (q1, q2), (one, aa, bb) in zip(rowsc, As):
            p = (q2-q1)/(1-q1) if q1 < 1 else F(0)
            B += [norm([(bb, 1)]), norm([(aa, p), (0, 1-p)]), norm([(one, q1), (0, 1-q1)])]
        L1 = U+[T]; L2 = B+[T]
        assert online(3, L1) == online(3, L2), "split online"
        assert prophet_state(3, L2) >= prophet_state(3, L1), "split prophet"
        assert online(3, L1)[3] == sum(a)
    print("T6 k=3 splitting: 30 arrays pass (online equal, prophet weakly larger)")
    # k=4 negative control: continuation (1,1/2,1/4,0); row {1,1/2} each 1/2
    h = F(1, 2)
    suf, As, a = rowlist(4, [(h, h, h), (0, h, h)])
    assert a == [1, h, F(1, 4), 0], a
    row = norm([(1, h), (h, h)])
    v1 = online(4, [row]+suf+[T]); v2 = online(4, [norm([(h, 1)]), norm([(1, h), (0, h)])]+suf+[T])
    print("k=4 control 4th marginal row vs split:", v1[4]-v1[3], v2[4]-v2[3])
