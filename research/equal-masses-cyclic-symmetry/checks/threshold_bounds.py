"""Exact rational checks for threshold.md. No numerical library or source data."""
from fractions import Fraction as F
from math import factorial


def test(truth):
    if not truth:
        raise ArithmeticError("threshold inequality failed")


def exp_gt(x, y):
    # Lower Taylor sum for positive x
    test(x > 0 and sum(x**j / factorial(j) for j in range(40)) > y)


def log_box(n, a, b):
    # 2 atanh series and geometric remainder for log n
    t = F(n-1, n+1)
    s = 2*sum(t**(2*j+1)/(2*j+1) for j in range(120))
    test(a < s and s + 2*t**241/(241*(1-t*t)) < b)


pi0, pi1 = F('3.14159'), F('3.14160')
# Machin's identity with consecutive alternating sums
def arctan_sum(n, count):
    return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(count))


test(pi0 < 16*arctan_sum(5,8)-4*arctan_sum(239,9))
test(pi1 > 16*arctan_sum(5,9)-4*arctan_sum(239,8))
log_box(2, F('.6931'), F('.6932'))
log_box(10, F('2.30258'), F('2.30259'))
harmonic = sum(F(1, j) for j in range(1, 1001))
test(harmonic - 3*F('2.30259') - F('.001') > F('.576'))
test(harmonic - 3*F('2.30258') < F('.579'))
test((F('.576')-F('.694'))/(2*pi0) > -F('.02'))
test((F('.579')-F('.693'))/(2*pi1)+(1-2/pi1)/4+F('1e-10') < F('.08'))
low, high = F('.1588'), F('.1603')
test(low < 1/(2*pi1)-F('.02')/76)
test(high > 1/(2*pi0)+F('.08')/76)
c, gamma, kappa = F('.186'), F('.26'), F('.36')
x = 1/(76*low)
test((1-x)/(5-x) > c and 1/(5-x) < F('.205'))
test(gamma+2*kappa < 1 and gamma+gamma**2/(2*(1-kappa)) < (1-kappa)/2)

# Elliptic integrals and averages
t = F('.08')
test(1-(1+x/2)**-2 < t)
exp_gt(2*F('2.66'), 16/t)
emax = 1 + t/2*(F('2.66')-F('.5')) + t*t*F('2.66')
test(emax/(pi0*low) < F('2.24') < 76*F('.03'))
test(1/(pi1*high*F('1.03')*F('1.015')) > F('1.899'))
tau = F('.049')
test(F('.03')*F('2.03') < F('.247')**2)
test(4*(1-pi1*F('.247')/4)/pi1/(F('2.24')*F('2.03'))**2 > tau)
a2, a3, a4 = F('.265'), F('.102'), F('.039')
test(1/F('3.78') < a2 and (1+F('1.031')**2)/F('3.78')**3 < a4)
test(a2*a4 < a3*a3)

# Core frequencies and chord interpolation
exp_gt(F(9), 8000)
test((1-(pi1/8)**2/6)**2 * 67/F('76.51') > F('.8'))
test(76/(pi1**2 * F('76.51')) > F('.1'))
test(pi1**2/6 < F('1.646'))
u = F('3.4')
test(1+2*(F('.205')+F('.646')/F('3.2')+F('.005')+F('.001')) < low*u*u)
test((2*pi1)**3 < (4*F('3.95'))**2)
test(pi1**2*(pi1/2)**2 < 25)
test(24*(pi1/2)**3*F('1.203')/F('.99')**3 < 120)
test(sum(F(1,j**3) for j in range(1,101))+F(1,20000) < F('1.203'))
test(3/F('1.07')**4 < F('2.3') and F('1.07')**3 < F('1.25'))

# All five tests reduce to C L P^j / N < bound.
# Use exp(1) > 2.71828. Raise the comparison to d to remove a root.
A, H, D, E, G = map(F, ('1e-12','1e-9','1e-4','.004','.002'))
test(sum(F(1,factorial(j)) for j in range(11)) > F('2.71828'))
for L, d, cap in [(94,11,None), (110,10,None), (85,1,240), (76,1,12)]:
    if cap:
        exp_gt(F(L,10), cap)
    for j, bound in [(2,A*A), (0,tau*H**3), (6,tau*D**3/729),
                     (3,tau*E**6/(40**6*216)), (7,tau*G**2*(20*c/(25*81))**2)]:
        decay = d if cap else d-j
        test(decay*L > d)
        test((L*(cap or 1)**j/bound)**d < F('2.71828')**(L*decay))
    print(f"L >= {L}, " + (f"P <= {cap}" if cap else f"P^{d} <= N") + ": five scale bounds pass")

# Numerical budgets in the proof
# Since P >= 12 and L >= 76, L/N and PL/N are at most A^2,
# and sqrt(PL/N) <= A. J >= N^(3/4)/3 in the Fourier tail.
test(90 < F('.001')*F('2.71828')**38)
test(F('.22')**2 < tau)
test(F('1.08')**3 > F('1.25') and F('1.08')**2 < F('1.2'))
test(F('1.08')+E < F('1.1'))
test(F('1.899')-2*H > F('1.89') and F('1.03')+2*H < F('1.031'))
test(F('1.031') + F('2.2')*D < F('1.04'))
test(2*(20*u)**2 < 100**2 and 100*A**2 < F('1e-10'))
test(4*2*20*A < F('1e-9'))
test(40**2*D**3 < F('.001')**2)
test(H/12 < F('1e-5')**2)
test(F('3.6')*a4*F('.00001')/(20*c*tau) < F('.00001'))
test(4*pi1*a3*A/(20*c*F('.22')) < F('1e-9'))
test(F('1.01')*a2*u/(20*c) < F('.245'))
test(F('.245')+G+F('.00001')+F('1e-9') < gamma)
test(6*F('2.3')*E/(1-E)**4 < F('.057'))
test(6*a4*2*H/tau < F('1e-8'))
chord = F('1e-9')
test(12*chord/(1-chord)**4 < F('1e-7'))
test(F('1e-8') + 3*H + 80*A/F('.22') < F('1e-7'))
test(12*pi1*a4*A**2/tau < F('1e-9'))
test((1+8*pi1*A**2/F('1.89'))/(1-100*A**2/F('1.89'))**4 < F('1.01'))
cross = 2*a3*(u*u*A**2+2*u*A/F('.22'))+600*a4*A**2/tau
test(F('1.01')*cross < F('1e-8'))
test(120*D**3 + F('.057') + 2*F('1e-7') + F('1e-9') + F('1e-8') < kappa*c)
test(9/F('1.04') - F('.375')*(F('.1')+F(1,76)) - 4*pi1*a2/12
     > gamma**2*c*400/(1-kappa))
print("Threshold constants and saddle comparisons pass")
