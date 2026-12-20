"""Check the combinatorial claim actually proved in Appendix B: no split of the 11 states into two
nonempty groups P,Q with every P-member orthogonal to every Q-member on one side of a 2|5 cut.
Equivalent: the local nonorthogonality graph on that side is connected. Exact, from adjudicate.py data.
Also verify the POVM of the 5->2 protocol explicitly (floats, for illustration only) on every cut."""
import json, itertools, math
from adjudicate import ROWS, N, Q, local_ip, five_to_two, F
cert = json.load(open("../certificate.json"))
ours = [{int(k): tuple(v) for k, v in col.items()} for col in cert["axes"]]
def connected(adj):
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in range(N):
            if v not in seen and adj(u, v): seen.add(v); st.append(v)
    return len(seen) == N
worst = 0.0
for m, n in itertools.combinations(range(Q), 2):
    recv = [m, n]; send = [c for c in range(Q) if c not in recv]
    c5 = connected(lambda u, v: local_ip(ours, u, v, send) != 0)
    c2 = connected(lambda u, v: local_ip(ours, u, v, recv) != 0)
    # explicit POVM: rebuild Y from exact weights, normalise inputs, check sum_t |<omega_t|psi_i>|^2 = 1 and
    # that labels co-active on an outcome are orthogonal at the receiver.
    r = five_to_two(ours, recv); w = [F(x) for x in r["weights"]]
    G = [[w[i]*w[j]*local_ip(ours, i, j, send) for j in range(N)] for i in range(N)]
    rowsY = []
    for i in range(N):
        d = G[i][i] - sum(abs(G[i][j]) for j in range(N) if j != i)
        v = [0.0]*N; v[i] = math.sqrt(float(d)); rowsY.append(v)
    for i in range(N):
        for j in range(i+1, N):
            if G[i][j] != 0:
                g = float(G[i][j]); v = [0.0]*N; v[i] = math.sqrt(abs(g)); v[j] = math.copysign(math.sqrt(abs(g)), g); rowsY.append(v)
    for i in range(N):
        for j in range(N):
            s = sum(y[i]*y[j] for y in rowsY); worst = max(worst, abs(s - float(G[i][j]))/max(1.0, abs(float(G[i][i]))))
    for y in rowsY:
        act = [i for i in range(N) if y[i] != 0]
        assert len(act) <= 2 and (len(act) < 2 or local_ip(ours, act[0], act[1], recv) == 0)
    print(f"cut {{{m+1},{n+1}}}: nonorth graph connected on 5-side={c5}, 2-side={c2}; outcomes={len(rowsY)}")
print("max relative |Y^T Y - WGW| =", worst)
