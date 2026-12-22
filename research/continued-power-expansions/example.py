"""The two examples of the README, in ordinary floating point. Standard library only."""
from math import floor, pi

def expand(alpha, x, n):
    """The first n digits of x, and the numbers x_j from which they are read."""
    digits, numbers = [], []
    for _ in range(n):
        a = floor(x)
        digits.append(a); numbers.append(x)
        if x == a: break
        x = (x - a)**(-1/alpha)
    return digits, numbers

def value(alpha, digits):
    """a0 + 1/(a1 + 1/(a2 + ...)^alpha)^alpha, computed from the inside."""
    x = 0.0
    for a in reversed(digits[1:]):
        x = (a + x)**(-alpha)
    return digits[0] + x

for alpha in (1, 2):
    digits, numbers = expand(alpha, pi, 10)
    print("pi, alpha =", alpha)
    print("  digits  ", digits)
    print("  numbers ", " ".join("%.4f" % x for x in numbers[:6]))
    print("  values  ", " ".join("%.5f" % value(alpha, digits[:k]) for k in range(1, 8)))
print("values after n and after n + 1 digits")
N = (20, 200, 20000)
ones = [1]*20002
twos = [2 if j and j % 10 == 0 else 1 for j in range(20002)]     # a_10 = a_20 = ... = 2
for alpha in (3, 4.14, 4.2, 6):
    for name, c in (("all ones        ", ones), ("every tenth is 2", twos)):
        print("  alpha = %-4s %s " % (alpha, name),
              "  ".join("n=%d: %.5f %.5f" % (n, value(alpha, c[:n+1]), value(alpha, c[:n+2])) for n in N))
