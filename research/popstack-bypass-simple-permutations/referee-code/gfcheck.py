# Count W_n for n<=80 by DP straight from the grammar definitions (no closed forms),
# compare with F_{2n-5} - [n odd].
N = 81
# Smirnov words over {l,a,b} by (first,last,length) via DP
L = 'lab'
cnt = {}  # (first,last) -> list by length
for f in L:
    for g in L:
        cnt[(f, g)] = [0]*N
cur = {(f, f): 1 for f in L}
for m in range(1, N):
    for k, v in cur.items():
        cnt[k][m] += v
    nxt = {}
    for (f, g), v in cur.items():
        for h in L:
            if h != g:
                nxt[(f, h)] = nxt.get((f, h), 0) + v
    cur = nxt
C = [sum(cnt[(f, g)][m] for f in 'la' for g in 'la') for m in range(N)]
C0 = [1] + [sum(cnt[(f, g)][m] for f in 'lb' for g in 'la') for m in range(1, N)]
U = [0]*N; D = [0]*N; Phi = [0]*N
U[2] = 1
for m in range(N):
    if m + 3 < N: U[m+3] += C[m]; D[m+3] += C0[m]
for m in range(N):
    if m + 1 < N: Phi[m+1] += U[m]
Phi[2] += 1
for m in range(N):
    if m + 3 < N: Phi[m+3] += C[m]
# tenure words: states by last item (start,'l','b','D')
T = {s: [0]*N for s in ('S', 'l', 'b', 'D')}  # count of tenure words of length m ending in state s
T['S'][0] = 1
for m in range(N):
    for s in ('S', 'l', 'b', 'D'):
        v = T[s][m]
        if not v: continue
        if s != 'l' and m+1 < N: T['l'][m+1] += v
        if s != 'b' and m+1 < N: T['b'][m+1] += v
        for k in range(3, N-m):
            if D[k]: T['D'][m+k] += v*D[k]
Tall = [sum(T[s][m] for s in T) for m in range(N)]
# tenure words not starting with b: start state transitions excluding first b
T0 = {s: [0]*N for s in ('S', 'l', 'b', 'D')}
T0['S'][0] = 1
for m in range(N):
    for s in ('S', 'l', 'b', 'D'):
        v = T0[s][m]
        if not v: continue
        if s != 'l' and m+1 < N: T0['l'][m+1] += v
        if s != 'b' and s != 'S' and m+1 < N: T0['b'][m+1] += v
        for k in range(3, N-m):
            if D[k]: T0['D'][m+k] += v*D[k]
T0all = [sum(T0[s][m] for s in T0) for m in range(N)]
def mul(a, b):
    c = [0]*N
    for i, x in enumerate(a):
        if x:
            for j in range(N-i):
                c[i+j] += x*b[j]
    return c
UT = mul(U, Tall)
# R = sum_{r>=1} (UT)^{r-1} Phi
R = Phi[:]
acc = Phi[:]
for _ in range(N):
    acc = mul(UT, acc)
    if not any(acc): break
    R = [x+y for x, y in zip(R, acc)]
Wc = [0] + mul(T0all, R)[:N-1]  # leading n
# condition (ii)
Wc[3] -= 1
for j in range(N):
    if 2*j+5 < N: Wc[2*j+5] -= 1
fib = [0, 1]
while len(fib) < 2*N: fib.append(fib[-1]+fib[-2])
ok = all(Wc[n] == fib[2*n-5] - (n % 2) for n in range(3, N))
print('grammar DP |W_n| == F_{2n-5}-[n odd] for 3<=n<=80:', ok, Wc[3:14])
