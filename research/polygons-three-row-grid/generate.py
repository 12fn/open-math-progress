"""Produce exact terms using the square-binomial polynomial in proof.md."""
from math import comb
from decimal import Decimal, localcontext
from pathlib import Path
import sys

def term(n):
    if n == 1:
        return 0
    u = n-2
    a = comb(2*n+u-1,u)
    b = 1
    total = 0
    for j in range(u//2+1):
        # Three consecutive coefficients of (1-x)^(-2n), descending.
        middle = a*u//(2*n+u-1)
        last = middle*(u-1)//(2*n+u-2)
        total += b*b*(a + 2*middle + last)
        u -= 2
        b = b*(n-1-j)//(j+1)
        a = last
    return total

def main():
    sys.set_int_max_str_digits(0)
    with localcontext() as ctx:
        ctx.prec = 70
        q = ((1+Decimal(5).sqrt())/2)**5
        with Path('terms.txt').open('w') as out:
            for n in [*range(1,101),500,2000,5000]:
                a = term(n)
                scaled = '-' if not a else format(q**n/(n*a), '.10f')
                print(n, a, scaled, file=out)

if __name__ == '__main__':
    main()
