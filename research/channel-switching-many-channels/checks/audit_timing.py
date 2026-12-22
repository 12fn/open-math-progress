"""A second certificate. Start with local derivatives and exponential moments.
Eliminate the unknown corner bias numerically at exact rational arguments.
Interpolate on positive odds. No imports from the first certificate.
"""
from fractions import Fraction as Q


def evaluate(B, R):
    b, r = Q(B, 1+B), Q(R, 1+R)
    a = 1-b
    p = a*(1-r)
    step = a*r
    # Mean and second moment of 1-exp(-Exp(b)).
    m = 1-b/(b+1)
    m2 = 1-2*b/(b+1)+b/(b+2)

    def section(d0, k):
        # d0 and k are D(0) and the difference between the two section slopes.
        # Compute the younger partial of the difference at (s,s).
        j0 = d0-k
        s_v = step*(d0-p*k)
        h_v = step*(b*(d0-a*k)/(b+1)+b*step*k/(b+2))
        bp = h_v-s_v

        def equations(X):
            # A is the occurrence of 'a' as a constant bias in the linear system.
            A = d0-r*X
            d_prime = r*(X-bp)
            # F0'(0) via (16), w'(0) via (12), w'(s)=s_v.
            # F0'(0) = -s_v + a L - a bp*(1-r) - a X*r
            # F0'(0)+p*d_prime = a L - a Y - step*d0
            Y = (s_v + a*bp*(1-r) + step*X - p*d_prime - step*d0)/a
            ds = A+Y
            L = X + (step*ds + s_v)/a
            # Good bias via the diagonal integral.
            exp_gain = step*(ds+d0-p*k)*m - k*step*step*m2
            discrepancy = X - (exp_gain - a*L/b)
            # Older derivative of R(s,0); younger derivative of extended R(s,s).
            ru = -step*d0 + step*d_prime + a*step*(j0-d0)
            rv = -step*step*k - s_v + a*(h_v-s_v)
            curv = ((1-p)*ru-rv)/(a*step)
            # J(0) >= integral of d0 - A*p(t)
            slack = j0 - b*(d0-A*a)/(b+1) - b*A*a/(b+2)
            return discrepancy, curv, slack

        residual = equations(Q(0))[0]
        pivot = equations(Q(1))[0]-residual
        if pivot <= 0:
            raise ArithmeticError('singular')
        zero, f, h = equations(-residual/pivot)
        if zero:
            raise ArithmeticError('elimination')
        denominator = pivot*b*(1+b)**2*(2+b)
        return f*denominator, h*denominator*(1+b)*(2+b)

    u, v = section(Q(1), Q(0))
    x, y = section(Q(0), Q(1))
    return -x, -y, v*x-u*y


def cardinal(n):
    # Degree n, nodes 1,...,n+1. Each list gives increasing powers.
    basis = []
    for i in range(1, n+2):
        poly = [Q(1)]
        for j in range(1, n+2):
            if i != j:
                poly = [(v-j*w)/(i-j) for v,w in zip([0]+poly, poly+[0])]
        basis.append(poly)
    return list(zip(*basis))


def interpolate(values, m, n):
    def product(left, right):
        return [[sum(x*y for x,y in zip(row, col)) for col in zip(*right)] for row in left]
    return product(product(cardinal(m), values), list(zip(*cardinal(n))))


def main():
    # Loose degree bounds before collecting common factors. See CHECKS.md.
    for index, (m,n) in enumerate(((5,8), (6,7), (11,15))):
        values = [[evaluate(i,j)[index]*(1+i)**m*(1+j)**n
                   for j in range(1, n+2)] for i in range(1, m+2)]
        array = interpolate(values, m,n)
        if not all(c.denominator == 1 and c >= 0 for row in array for c in row):
            raise ArithmeticError('coefficient sign')
        if not any(c for row in array for c in row):
            raise ArithmeticError('identically zero')
        # Additional off-node tests of the reconstruction
        for i,j in ((17,19),(25,2),(3,31)):
            if sum(c*i**s*j**u for s,row in enumerate(array)
                   for u,c in enumerate(row)) != evaluate(i,j)[index]*(1+i)**m*(1+j)**n:
                raise ArithmeticError('degree or interpolation')
        print('raw boundary system, lifted degrees', m,n,
              'coefficient sum', sum(map(sum,array)))


if __name__ == '__main__':
    main()
