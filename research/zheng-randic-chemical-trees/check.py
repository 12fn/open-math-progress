"""Standalone verifier. Only integer arithmetic, no floating point or generator imports."""
from pathlib import Path
import sys

S = 10**27
P = 10**85
BASE = ((2, 1), (2, 3), (1, 2), (1, 3), (1, 4), (4, 9))
TIMES = ('0.75', '0.8', '0.792629739681396490', '0.792629739681396491',
         '0.747061901846804971', '0.747061901846804972')


def require(ok, why):
    if not ok:
        raise ValueError(why)


def ratio(a, b, m, n, y):
    """Bound P * (y/S)^n / (a/b)^m by integers, m/n in (0,1).
    After prefix j, the exponent of the base in the denominator is floor(j*m/n).
    """
    low = high = P
    j = 0
    for digit in bin(n)[2:]:
        d = int(digit)
        k = 2*j+d
        e = (k*m)//n - 2*((j*m)//n)
        top = b**e * y**d
        bottom = P * a**e * S**d
        low = low*low*top//bottom
        high = (high*high*top + bottom-1)//bottom
        j = k
        require(high < 100*P, 'excessive enclosure width or value')
    return low, high


def certify(row, t):
    tokens = row.split()
    require(len(tokens) == 7 and tokens[0] == t, 'wrong exponent or row size')
    m = int(t[2:])
    n = 10**len(t[2:])
    vals = list(map(int, tokens[1:]))
    for (a,b), y in zip(BASE, vals):
        require(0 < y < 3*S, 'input out of range')
        require(ratio(a,b,m,n,y)[1] < P, f'lower bound at {t}, {a}/{b}')
        require(ratio(a,b,m,n,y+1)[0] > P, f'upper bound at {t}, {a}/{b}')
    return vals


def check(path):
    rows = Path(path).read_text(encoding='ascii').splitlines()
    require(len(rows) == len(TIMES), 'wrong row count')
    values = [certify(row,t) for t,row in zip(TIMES,rows)]
    # Expressions are coefficient rows, constant subtracted last.
    F = (4,4,0,2,1,0,11)
    B = (2,0,2,0,1,0,5)
    C = (1,1,0,0,0,1,3)
    A = (1,2,-1,1,0,0,3)
    for i, coeffs, sign in [(0,F,-1),(1,F,1),(1,B,-1),(1,C,-1),
                            (2,F,-1),(3,F,1),(4,A,-1),(5,A,1)]:
        # Integer lower bound for S times the expression with desired sign.
        lb = -sign*coeffs[-1]*S
        for c,y in zip(coeffs[:-1], values[i]):
            k = c*sign
            lb += k*(y+(k < 0))
        require(lb > 0, f'wrong sign at {TIMES[i]}')
    # Also check every coarser bound used in the handwritten table
    # and Lean, directly raising to the fourth or fifth power.
    for m,n,upper,lower in [
        (3,4,[1682,738,None,439,354,None],[None]*6),
        (4,5,[1742,723,575,None,330,523],[1741,722,None,415,329,None])]:
        for (a,b),hi,lo in zip(BASE,upper,lower):
            v = a**m * 1000**n
            if hi is not None:
                require(v < b**m * hi**n, 'coarse upper')
            if lo is not None:
                require(v > b**m * lo**n, 'coarse lower')
    require(4*1682+4*738+2*439+354 < 11000, 'F(3/4)')
    require(4*1741+4*722+2*415+329 > 11000, 'F(4/5)')
    require(2*1742+2*575+330 < 5000, 'B(4/5)')
    require(1742+723+523 < 3000, 'C(4/5)')
    require(2*2*9+4*6+4-7*9 == 1, 'double fork at 1')
    for (a,b),y in zip(BASE,(17411,7229,5743,4152,3298)):
        require(y**5 * b**4 < 10000**5 * a**4, 'example lower bound')
    require(41*17411+42*7229+5743+21*4152+9*3298 > 114*10000, 'example margin')


if __name__ == '__main__':
    try:
        check(sys.argv[1] if len(sys.argv)>1 else 'certificates/powers.txt')
    except (ValueError, OSError) as exc:
        sys.exit(f'REJECT {exc}')
    print('PASS. Integer inequalities, signs, and both 18-place enclosures verified.')
