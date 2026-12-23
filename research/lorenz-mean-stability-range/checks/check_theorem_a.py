"""Exact symbolic check (sympy) of every identity in Section 1 of proof.md: the main proof of Theorem A, the short proof by
classical identities, and the convergence statement for beta >= 2 sigma. Original variables x, y, z, with q = r - 1.
Written for this page. At the end, wrong constants are tried, and each must be rejected."""
from sympy import symbols, diff, expand, together, fraction, Matrix, eye, Poly, rem

s, b, q = symbols('sigma beta q', positive=True)
x, y, z, l, X = symbols('x y z lambda X')
r = q + 1
FIELD = (s*(y - x), r*x - y - x*z, x*y - b*z)


def dt(V, f=FIELD):
    return sum(diff(V, v)*g for v, g in zip((x, y, z), f))


def zero(E):
    return expand(fraction(together(E))[0]) == 0


def ok(name, E):
    if not zero(E):
        raise SystemExit('FAILED: ' + name)
    print('ok  ', name)


w = q - z
p = x**2 - b*q + 2*s*w
a = (s - 1)/(s + 1)
e = 2*s*(b + 1 - s)/(s + 1)
A = x**2/(2*s) - z
R = (x + s*y)**2/(2*s) + s*w**2/2
G = -(x**2 + s*y**2 + s*z**2 - 2*q*s*z)/(2*s)
T = b*q**2 - x**2*z

print('Main proof (Sections 1.1 to 1.4)')
N = r/s*x**2 + y**2 + (z - 2*r)**2
ok("boundedness: N'", dt(N) - (-2*r*x**2 - 2*y**2 - b*(z - 2*r)**2 - b*z**2 + 4*b*r**2))
ok("A' = beta z - x^2", dt(A) - (b*z - x**2))
ok("R' = w(x^2 + sigma beta z)", dt(R) - w*(x**2 + s*b*z))
ok("p' = -2 sigma p + 2 sigma(2 sigma - beta) w", dt(p) - (-2*s*p + 2*s*(2*s - b)*w))
ok('(A1)', T - (s*b*w**2 - (s - 1)*b*q*w) - dt(q*A + R))
ok('(A2)', w*p - (s*(b + 2)*w**2 - (s + 1)*b*q*w) - dt(R))
ok('(A3)', p**2 - (2*s - b)*w*p + dt(p**2/(4*s)))
ok('a(2 sigma - beta) = beta - e', a*(2*s - b) - (b - e))
ok('(A4)', T - (e*w**2 + a*w*p) - dt(q*A + (1 - a)*R))


def cert(c):
    return T - dt(q*A + (1 - a)*R + c*p**2/(4*s))


main = ((a*p + e*w)**2 + b*e*w**2)/(b + e)
ok('(A5) with c = a^2/(beta + e)', cert(a**2/(b + e)) - main)
ok('constant of the Lean file, theta >= 0', cert(a**2/b) - ((a*p + e*w/2)**2/b + e*(1 - e/(4*b))*w**2))
ok('constant of the Lean file, theta <= 0', cert(a**2/e) - ((a*p + (2*e - b)*w/2)**2 + b*(4*e - b)/4*w**2)/e)
J = Matrix(FIELD).jacobian([x, y, z]).subs({x: X, y: X, z: q})
P3 = Poly(expand((l*eye(3) - J).det()), l).all_coeffs()
P3 = [expand(rem(k, X**2 - b*q, X)) for k in P3]
ok('characteristic polynomial at C+ and C-', sum((u - v)**2 for u, v in zip(P3, [1, s + b + 1, b*(r + s), 2*s*b*q])))
ok('Routh-Hurwitz quantity', P3[1]*P3[2] - P3[3] - b*(r*(b + 1 - s) + s*(s + b + 3)))

print('Short proof by classical identities (Section 1.5)')
ok("Goluskin's Table 5: x^2 z = beta(1+sigma)(r-1) z - beta sigma z^2, on average",
   x**2*z - (b*(1 + s)*q*z - b*s*z**2) + dt(q*A + R))
ok('Knobloch: (y-x)^2 = beta(q w - w^2), on average', (y - x)**2 - b*(q*w - w**2) - dt(G))
C = 2*b*(b + 1 - s)/(b + 2)
V1 = q*A + R - b/(b + 2)*R + b/((b + 2)*(2*s - b))*p**2/(4*s)
ok('(A6) for beta < 2 sigma', T - C*q*w - b*p**2/((b + 2)*(2*s - b)) - dt(V1))
three = C*w**2 + C/b*(y - x)**2 + b*p**2/((b + 2)*(2*s - b))
ok('(A7) three squares', T - three - dt(V1 - C/b*G))
ok('lower bound on the mean of w^2', w**2 - (b*(s + 1)/(s*(b + 2))*q*w + p**2/(s*(b + 2)*(2*s - b)))
   - dt((p**2/(4*s)/(2*s - b) - R)/(s*(b + 2))))

print('Convergence for beta >= 2 sigma (Section 1.6)')
d = b - 2*s
Lyap = (s + 1)*G + R - p**2/(4*s*d)
ok('beta > 2 sigma', (s + 1)*(y - x)**2 + (x**2 - b*z)**2/d - dt(Lyap))
ok('beta = 2 sigma', ((s + 1)*(y - x)**2 + w*p - dt((s + 1)*G + R)).subs(b, 2*s))

print('Wrong constants')
wrong = {
    '(A5) with 2 beta e in place of beta e': cert(a**2/(b + e)) - ((a*p + e*w)**2 + 2*b*e*w**2)/(b + e),
    '(A5) with c doubled': cert(2*a**2/(b + e)) - main,
    '(A5) with sigma + 1 in place of sigma in the squares only': cert(a**2/(b + e)) - main.subs(s, s + 1),
    '(A6) with beta + 2 - sigma in place of beta + 1 - sigma':
        T - 2*b*(b + 2 - s)/(b + 2)*q*w - b*p**2/((b + 2)*(2*s - b)) - dt(V1),
    '(A7) with the term (y-x)^2 left out': T - three + C/b*(y - x)**2 - dt(V1 - C/b*G),
    '(A1) for a system with 2y in place of y': T - (s*b*w**2 - (s - 1)*b*q*w)
        - dt(q*A + R, (s*(y - x), r*x - 2*y - x*z, x*y - b*z)),
}
for name, E in wrong.items():
    if zero(E):
        raise SystemExit('FAILED, a wrong input was accepted: ' + name)
    print('rejected:', name)
print('THEOREM A: ALL IDENTITIES EXACT, 6 wrong inputs rejected')
