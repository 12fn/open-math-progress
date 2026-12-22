"""Pipe these elementary enclosures to bounds.cpp. Python 3, standard library."""
import sys
from decimal import Decimal as D, getcontext

getcontext().prec = 90
N, M, L = map(int, sys.argv[1:]) if sys.argv[1:] else (4096, 1024, 128)
assert 1 <= N <= 8192 and N % 4 == 0 and 1 <= M <= 4096 and 2 <= L <= 512 and L % 2 == 0
scale = 1 << 48
print(N, M, L)
def send(x, allowance=0):
    # 1 extra grid unit on each side for Decimal error.
    assert x >= 0
    print(max(0, int((x-allowance)*scale)-1), int((x+allowance)*scale)+2)

def step(x):
    send((x.ln()/N).exp())

for i in range(1, 2*M+1):
    step(D(i)/M)
    if i > M:
        z = D(i-M)/i
        send(z)
        step(z)

# gamma lies between H_K-log(K+1) and H_K-log K.
# Tighten by bounding log(j/(j-1))-1/j between 1/(2j^2)
# and 1/(2j(j-1)) for j>K, then summing.
K = 32768
harm = sum(D(1)/j for j in range(1,K+1))
gamma = harm - D(K).ln() - D(1)/(2*K)
# log(e^(gamma*s) Gamma(1+s)), Euler product with first two terms separate.
coeff = [D(0)]*41
for j in range(3,K+1):
    y = D(1)/j
    term = y
    for k in range(2,41):
        term *= -y
        coeff[k] -= term
for k in range(2,41):
    coeff[k] /= k
coeff[2] += D(1)/(2*K)
def logprod(s):
    h = D(0)
    for k in range(40,1,-1):
        h = coeff[k] + s*h
    return s*s*h + s*D('1.5') - ((1+s)*(1+s/2)).ln()

for a in (1,2,4,6):
    theta = D(a)/4
    for j in range(N*a//4+1):
        send((theta*gamma-logprod(D(j)/N)).exp(), D('0.00000004'))
    # weights for Jensen lower and secant upper, x^(theta-1) dx
    n = 5*L//2
    X = [(D(j)/L)**4 for j in range(n+1)]
    T = [(D(j)/L)**a for j in range(n+1)]
    w = [D(0)]*(n+1)
    def node(x, weight):
        term = D(1)
        ein = D(0)
        for k in range(1,241):
            term *= -x/k
            ein -= term/k
        send(weight*(-x).exp())
        send((-theta*ein).exp())
        send((ein/N).exp())
        send((-x/M).exp())
    for i in range(n):
        l, r = X[i:i+2]
        mass = (T[i+1]-T[i])/theta
        mean = (r*T[i+1]-l*T[i]) / ((theta+1)*mass)
        node(mean, mass)
        w[i] += mass*(r-mean)/(r-l)
        w[i+1] += mass*(mean-l)/(r-l)
    for x, weight in zip(X,w):
        node(x, weight)
