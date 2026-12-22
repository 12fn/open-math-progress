"""Exact rational certificate for the central coefficient. Python 3 stdlib."""
from fractions import Fraction as Q

# Sum the first N terms. The term at N begins a tail bounded by
# a geometric series of ratio 2/3. See PROOF.md for both recurrences.
def bounds(term, ratio, N):
    partial = Q(0)
    for j in range(N):
        partial += term
        term *= ratio(j)
    return partial, partial + 3*term

def B(x):
    # exp(64) Gamma(x) / 64^x. Bound the integral above 64 by 65.
    assert 0 < x <= 2
    lo, hi = bounds(1/x, lambda j: 64/(x+j+1), 192)
    return lo, hi + 65

def A(n, k):
    assert 0 < n < 1 and k in (1, 3)
    def ratio(j):
        return (j+1+(3-k)*n)*(3*n+j)/(2*(j+1)*(3*n+j+1))
    return bounds(1/(3*n), ratio, 96)

def F(n):
    c, C = B(3*n)
    d, D = B(1-n)
    e, E = B(n)
    a, b = A(n, 3)
    f, g = A(n, 1)
    return 64*c*d*a/(n*E**2*g), 64*C*D*b/(n*e**2*f)

def display(label, lo, hi, places=20):
    assert lo <= hi
    def dec(i):
        sign = '-' if i < 0 else ''
        u, v = divmod(abs(i),10**places)
        return f"{sign}{u}.{v:0{places}d}"
    print(label, '[', dec((lo*10**places)//1), ',',
          dec(-((-hi*10**places)//1)), ']')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions execute")
    n = Q(3,5)
    l, h = F(n)
    display("F(3/5)", l, h)
    assert h < 1
    # Enclose 2^(-9/5) by fifth powers.
    x = Q('0.28717458874925875169')
    y = x + Q(1,10**20)
    assert 512*x**5 < 1 < 512*y**5
    f, g = A(n, 1)
    lower, upper = (l-1)*n*y*g/2, (h-1)*n*x*f/2
    display("S'(0+) at n=3/5", lower, upper)
    assert Q('-.012188708305122') < lower <= upper < Q('-.012188708305121')

    for endpoint, sign in [('0.627237841009447', -1),
                           ('0.627237841009448', 1)]:
        l, h = F(Q(endpoint))
        display("F("+endpoint+") - 1", l-1, h-1)
        assert h < 1 if sign < 0 else l > 1
    print("All rational inequalities passed.")
