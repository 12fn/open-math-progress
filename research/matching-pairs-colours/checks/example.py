"""The worked examples and the table of README.md, computed draw by draw. Standard library only.
usage: example.py            prints the numbers
A drawer has one special colour with share x and n other colours with share (1-x)/n each. Every draw is independent.
Method 1: draw two at random, put them back, repeat until they match.  Method 2: keep everything, stop at the first match."""
from fractions import Fraction as F
from math import sqrt

def method1(n, x):                     # chance that the pair has the special colour
    return x*x/(x*x + (1-x)**2/n)

def socks(n, x):                       # exact for fractions: j ordinary colours seen once, special seen once or not
    y = (1-x)/n
    one = x*0 + 1
    keep = {(0, 0): one}               # (special seen, number of ordinary colours seen) -> chance
    hit = x*0
    for _ in range(n+2):
        new = {}
        for (s, j), w in keep.items():
            if s: hit += w*x
            else: new[1, j] = new.get((1, j), 0) + w*x
            if j < n and w*(n-j)*y > 1e-19: new[s, j+1] = new.get((s, j+1), 0) + w*(n-j)*y
        keep = new
    return hit

def shoes(n, x, stop=1e-15):           # left, right, left, ...; a, b = ordinary colours seen on the side to move, on the other side
    y = (1-x)/n
    keep = {(0, 0, 0, 0): 1.0}         # (special here, special there, a, b)
    hit = 0.0
    while keep:
        new = {}
        def put(k, w):
            if w > stop: new[k] = new.get(k, 0.0) + w
        for (s, t, a, b), w in keep.items():
            if t: hit += w*x
            else: put((0, 1, b, a), w*x)                   # special shoe on this side now; sides swap roles
            if a: put((t, s, b, a), w*a*y)                 # an ordinary colour this side already has
            if n-a-b > 0: put((t, s, b, a+1), w*(n-a-b)*y) # a new ordinary colour
        keep = new
    return hit

def best(f, lo, hi, tol):              # golden section; the function has one hump
    g = (sqrt(5)-1)/2
    a, b = lo, hi
    p, q = b-g*(b-a), a+g*(b-a)
    fp, fq = f(p), f(q)
    while b-a > tol:
        if fp < fq: a, p, fp = p, q, fq; q = a+g*(b-a); fq = f(q)
        else: b, q, fq = q, p, fp; p = b-g*(b-a); fp = f(p)
    x = (a+b)/2
    return x, f(x)

if __name__ == "__main__":
    x = F(3, 4)
    print("three white socks to one black: method 1", method1(1, x), " method 2", socks(1, x))
    assert (method1(1, x), socks(1, x)) == (F(9, 10), F(27, 32))
    x = F(37, 100)
    X, Y = method1(9, x), socks(9, x)
    Z = shoes(9, 0.37)
    print("ten colours, red 37%%, nine others 7%% each: method 1 %.4f  socks %.4f  shoes %.4f" % (X, Y, Z))
    print("   errors: socks %.4f  shoes %.4f" % (X-Y, X-Z))
    print("   exact: method 1 =", X, " socks =", Y)
    assert "%.3f %.3f %.3f" % (X, Y, Z) == "0.756 0.628 0.635"
    print("worst drawers with n+1 colours (left: socks; right: shoes; 1000 colours of shoes: checks-every-n/shoe_table.py)")
    print("%6s | %8s %8s %8s %9s | %8s %8s %8s %9s" % ("n", "x", "method 1", "method 2", "error", "x", "method 1", "method 2", "error"))
    for n in (1, 2, 9, 99, 999, 9999):
        lo, hi = 1.0/(n+1), min(0.999, 5/sqrt(n))
        x, d = best(lambda z: method1(n, z)-socks(n, z), lo, hi, 1e-7)
        row = "%6d | %8.5f %8.5f %8.5f %9.6f" % (n, x, method1(n, x), socks(n, x), d)
        if n > 1 and n < 100:
            x, d = best(lambda z: method1(n, z)-shoes(n, z), lo, min(0.95, 4/sqrt(n)), 1e-7)
            row += " | %8.5f %8.5f %8.5f %9.6f" % (x, method1(n, x), shoes(n, x), d)
        elif n == 1:
            x, d = best(lambda z: method1(1, z)-shoes(1, z), 0.5, 0.999, 1e-7)
            row += " | %8.5f %8.5f %8.5f %9.6f" % (x, method1(1, x), shoes(1, x), d)
        print(row, flush=True)
        assert " ".join(row.split()[2:6]) == {1: "0.69666 0.84063 0.77978 0.060847", 2: "0.58201 0.79498 0.71069 0.084294",
            9: "0.35650 0.73421 0.60569 0.128522", 99: "0.13450 0.70507 0.53985 0.165227",
            999: "0.04597 0.69876 0.52135 0.177409", 9999: "0.01494 0.69702 0.51566 0.181357"}[n]
        assert " ".join(row.split()[7:]) == {1: "0.68832 0.82985 0.79119 0.038656", 2: "0.56604 0.77287 0.70588 0.066981",
            9: "0.34812 0.71963 0.59734 0.122286", 99: "0.13489 0.70647 0.53375 0.172713"}.get(n, "")
