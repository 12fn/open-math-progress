"""The hand examples of the paper and of the README, exact integers, from the list of all tableaux."""
from tableaux import polynomial, tableaux, total, weight, words

names = ("alpha", "beta", "gamma", "delta", "q")


def show(word):
    terms = []
    for exps, c in sorted(polynomial(word), key=lambda t: (-sum(t[0][:4]), t[0][4])):
        assert c == 1
        terms.append("*".join(x if e == 1 else "%s^%d" % (x, e) for x, e in zip(names, exps) if e))
    return " + ".join(terms)


print("1. One grey letter, one black or white letter: the four weights")
for w in ("DA", "AD", "AE", "EA"):
    print("   p(%s) = %s" % (w, show(w)))
for al, be, ga, de in ((2, 3, 1, 6), (3, 5, -5, -3)):   # alpha beta = gamma delta
    v = {w: weight(w, al, be, ga, de, -1) for w in ("DA", "AD", "AE", "EA")}
    assert v["DA"] == -v["AD"] != 0 and v["AE"] == -v["EA"] != 0
    print("   q = -1, (alpha, beta, gamma, delta) = %s:" % ((al, be, ga, de),), v, "total", sum(v.values()))

print("2. One grey letter, q = -1, gamma = -beta, delta = -alpha; here alpha = 1, beta = 2")
for n in range(1, 5):
    v = {w: weight(w, 1, 2, -2, -1, -1) for w in words(n, 1)}
    print("   n = %d: total %d, %d of %d weights are not 0" % (n, sum(v.values()), sum(x != 0 for x in v.values()), len(v)),
          " ".join("%s:%d" % x for x in v.items()) if n < 3 else "")
for al in range(-4, 5):                                 # degree at most 2n = 6 in the rates
    for be in range(-4, 5):
        assert all(total(n, 1, al, be, -be, -al, -1) == 0 for n in (1, 2, 3))
        assert all(weight(w, al, be, -be, -al, -1) == 0 for w in words(3, 1))
        assert [weight(w, al, be, -be, -al, -1) for w in ("DA", "AD", "AE", "EA")] == \
            [s * (al + be - 2) for s in (al, -al, be, -be)]
print("   for all 81 pairs of rates from -4 to 4: totals 0 for n = 1, 2, 3, all weights 0 for n = 3")

print("3. All four rates equal to a, q = -1 (the case of the conjecture): coefficients of the powers of a")
for r, sizes in ((0, (1, 2, 3)), (1, (1, 2)), (2, (1, 2, 3)), (3, (1, 2)), (4, (1, 2, 3))):
    for n in sizes:
        count = zero = 0
        for w in words(n, r):
            c = {}
            for (i, j, k, l, e), m in polynomial(w):
                c[i + j + k + l] = c.get(i + j + k + l, 0) + (-1) ** e * m
            count += 1
            zero += not any(c.values())
        assert zero == (count if n >= (1 if r % 2 else 3) else zero) and (zero == count) == (n >= (1 if r % 2 else 3))
        print("   r = %d, n = %d: %d of %d weights are the zero polynomial" % (r, n, zero, count))
signs = {tuple(sum(e % 2 == s for _, e in tableaux(w)) for s in (0, 1)) for w in words(3, 2)}
print("   r = 2, n = 3: numbers of tableaux with sign +1 and -1 in each of the 80 weights:", signs)

print("4. Characteristic 0 is needed: q = -1, alpha = x delta, gamma = -x beta, r = 4, n = 2")
z, odd = {}, 0
for w in words(2, 4):
    p = {}
    for (i, j, k, l, e), m in polynomial(w):
        key = (i + k, j + k, i + l)                     # exponents of x, beta, delta
        p[key] = p.get(key, 0) + (-1) ** (e + k) * m
    odd += any(c % 3 for c in p.values())
    for key, c in p.items():
        z[key] = z.get(key, 0) + c
z = {k: c for k, c in z.items() if c}
assert z and all(c % 3 == 0 for c in z.values())
print("   the total is not 0, all its %d coefficients are divisible by 3; weights not 0 modulo 3: %d of 60" % (len(z), odd))
