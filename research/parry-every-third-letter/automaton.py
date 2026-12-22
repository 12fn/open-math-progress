"""The small automaton of the README, the polynomial step of the proof, and the other residues."""
# state: (next state on digit 0, 1, 2, 3); '-' is the dead state
T = {'S': 'SA--', 'A': 'BF--', 'B': '--CF', 'C': '--DF', 'D': '-EF-', 'E': '--BF',
     'F': '----', '-': '----'}

def system(a, N):
    b = a-1
    U = [1, a+1, a*(a+2)]
    U.append(a*U[2] + b*U[1] + 1)
    while len(U) < N:
        U.append(a*U[-1] + b*U[-2] + a*U[-4])
    return U

def greedy(n, U):
    w = []
    for u in reversed([u for u in U if u <= n]):
        w.append(n//u)
        n %= u
    return w

U = system(3, 30)
places = set(U)
hits = []
for k in range(200000):
    q = 'S'
    for d in greedy(k, U):
        q = T[q][d]
    assert (q == 'F') == (3*k in places)
    if q == 'F':
        hits.append(k)
print('automaton agrees with x[3k] for k < 200000, ones at', *hits)

def mul(p, q):                      # coefficients from the constant term up
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r

# a[(X^4-1)(X^2/a - X) - (bX^3+bX^2+X+b)] = (X^2+b)(X^4-aX^3-bX^2-a).
# Each coefficient is a polynomial in a of degree at most 2, so 3 values of a would be enough.
for a in range(2, 41):
    b = a-1
    left = mul([-1, 0, 0, 0, 1], [0, -a, 1])
    for i, c in enumerate([b, 1, b, b]):
        left[i] -= a*c
    assert left == mul([b, 0, 1], [-a, 0, -b, -a, 1])
print('polynomial identity holds')

# U_n/a = 1 + value of the first n letters of 10(bb1b)(bb1b)...
for a in range(2, 41):
    b = a-1
    U = system(a, 80)
    word = [1, 0] + [b, b, 1, b]*20
    for n in range(2, 80):
        assert U[n] == a*(1 + sum(d*u for d, u in zip(word[:n], reversed(U[:n]))))
    assert [u % a for u in U] == [1, 1] + [0]*78
print('prefix formula and residues hold for a = 2..40, n < 80')
