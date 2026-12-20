"""M1 vs M2 agreement on all single-colour mutants of certificate words (non-trivial inputs)."""
from refcheck import colouring, m1, m2, load
C='../cert/cert_k%d.json'
for k, ns in ((1, range(4, 12)), (2, (5, 7, 11, 20, 23)), (3, (7, 10, 13, 29)), (5, (11, 17))):
    _, a, N0, W = load(C % k)
    tot = acc = dis = 0
    for n in ns:
        w = W[n]
        for i in range(n):
            for p in range(3):
                for c in range(5):
                    if c == w[i][p]: continue
                    w2 = list(w); l = list(w2[i]); l[p] = c; w2[i] = tuple(l)
                    adj, col = colouring(w2, n, k)
                    r1, r2 = m1(adj, col)[0], m2(adj, col)[0]
                    tot += 1; acc += r1; dis += r1 != r2
    print(f'k={k}: mutants {tot}, accepted {acc}, M1/M2 disagreements {dis}')
