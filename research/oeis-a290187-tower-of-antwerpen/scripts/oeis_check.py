# replay the two examples of the OEIS entry under the model, compare the OEIS data with the true minima
from construct import replay
ex1 = "23-12-32-31-23"
ex2 = "31-21-23-13-13-13-12-31-31-31-32-12-12-12-31-21-21-21-23-13-13-12-31"
for n, ex in ((1, ex1), (2, ex2)):
    mv = [(int(t[0]) - 1, int(t[1]) - 1) for t in ex.split("-")]
    print("OEIS example n=%d: %d moves, legal and reaches the goal: %s" % (n, replay(n, mv), "yes"))
oeis = [5, 23, 68, 168, 377, 801, 1657, 3377, 6825, 13729, 27545, 55185]
print(" n  OEIS  12*2^n-8n-10  27*2^(n-1)-8n-15  excess")
for n, v in enumerate(oeis, 1):
    t = 5 if n == 1 else 12 * 2**n - 8 * n - 10
    print("%2d %6d %6d %6d %6d" % (n, v, t, 27 * 2**(n-1) - 8 * n - 15, v - t))
