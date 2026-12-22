"""Independent checks via Laplace transforms, a reset kernel and a Fourier mode."""
from sympy import (Matrix, Rational, cancel, cos, diff, eye, factor, pi, sin,
                   symbols, trigsimp, zeros, simplify)

x, z, a, b, f, g, h, k, y = symbols('x z a b f g h k y')
s = a + b


def equal(left, right):
    error = cancel(left - right)
    if error != 0:
        raise ArithmeticError(factor(error))


def coefficients(expr):
    # Transform E[exp(-z T)] at zero, then mean and raw second moment.
    return [factor((-1)**j * diff(expr, z, j).subs(z, 0)) for j in range(3)]


def passages():
    # Forward discounted occupancies of the two free states. Transform of
    # product flux obtained by multiplying by capture and completion factors.
    for weight, rate, extra in [(Rational(3,4), 1, 2*x), (1, Rational(1,2), 4*x*x+2*x)]:
        free = Matrix([[2*z+1+3*x, -1], [-1, 2*z+1+x]])
        occ = 2 * free.inv() * Matrix([weight, 1-weight])
        flux = x/2 * (3*occ[0]/(1+z) + occ[1]*rate/(rate+z))
        total, mean, second = coefficients(flux)
        equal(total, 1)
        equal(mean, 1+1/x)
        equal(x*x*(second-mean**2), 1+x*x+extra/(3*x+4))
    print("PASS: both four-state specializations from product flux")

    # Integrate each exponential of the pooled survival against 1 and 2t.
    terms = [(x**3, 2), (-x-x**2, 1+x), (1, 2*x)]
    denom = (x-1)*(x**2-1)
    mean = sum(c/d for c,d in terms)/denom
    second = sum(2*c/d**2 for c,d in terms)/denom
    equal(mean, (1+1/x)/2)
    equal(4*x*x*(second-mean**2), 1+x*x+2*x*x/(1+x)**2)
    print("PASS: pooled two-enzyme interval moments")


def reversible():
    success = 1/(1+k)
    H = g+h
    p = f*h/(f+H)
    tau = success/p
    q, u = k*p, k*f*h/H
    # Discounted return and release fluxes within each visit.
    B = Matrix([[z+f+u, -g], [-f, z+H]])
    V, W = B.inv() * Matrix([1,0])
    returning = [q/(z+p+q), u*V]
    releasing = [p/(z+p+q), h*W]
    visits = [coefficients(i+j) for i,j in zip(returning, releasing)]
    exits = [coefficients(i) for i in returning]
    for visit, back in zip(visits, exits):
        equal(visit[0], 1)
        equal(visit[1], tau)
        equal(back[0], 1-success)
    equal(visits[0][2]-visits[1][2], 2*(success/(f*h)-tau*(1-success)/H))
    equal(exits[0][1]-exits[1][1], (1-success)*success/H)

    # Transform at a free state, including arbitrary numbers of returns.
    A0 = z+x+a-x*returning[0]
    A1 = z+x+b-x*returning[1]
    det = A0*A1-a*b
    flux = x*((A1-y*(A1-b))*releasing[0]+(a+y*(A0-a))*releasing[1])
    # Differentiate det * transform = flux at z=0. Keep expressions small.
    def at_zero(expr, j):
        return factor(diff(expr,z,j).subs(z,0))
    d0 = at_zero(det,0)
    equal(at_zero(flux,0), d0)
    m = factor((at_zero(det,1)-at_zero(flux,1))/d0)
    equal(m,(1+tau*x)/(success*x))
    second = (at_zero(flux,2)-at_zero(det,2)+2*at_zero(det,1)*m)/d0
    scaled = 1+(tau*x)**2+2*(1-success)*tau*x
    scaled -= 2*x*success*(a+y*x*success)*(x*success/(f*h)+(1-success)/H)/(x*success+s)
    equal(second, m**2+scaled/(x*success)**2)
    root = -s*(1+k)
    equal(cancel((x-root)*scaled).subs(x,root), 2*s*(a-s*y)*(k/H-s*(1+k)/(f*h)))
    example = scaled.subs({a:1,b:1,f:2,h:2,g:1,k:Rational(1,4),y:0})
    equal(example,x**2+Rational(28,15)-13/(3*(2*x+5)))
    equal(sum(c*example.subs(x,i) for i,c in enumerate([-1,3,-3,1],1)),Rational(16,693))
    equal(scaled.subs({a:1,b:1,f:2,h:2,g:0,k:0,y:0}),1+x*x-x*x/(2*(x+2)))
    print("PASS: reversible visits, restart law, full transform moments, residue, example and limit")


def resets():
    l, r = symbols('t_A t_B')
    capture = x*(x*eye(2)-Matrix([[-a,a],[b,-b]])).inv()
    embedded = Matrix([[1-l,l],[r,1-r]])*capture
    prob = cancel(embedded[0,1]/(embedded[0,1]+embedded[1,0]))
    equal(prob,(a+l*x)/(s+(l+r)*x))
    equal(prob.diff(x)*(s+(l+r)*x)**2,b*l-a*r)
    print("PASS: branch transition matrix and stationary capture weights")


def modes():
    angle = pi/5
    jump = 3/sin(angle)
    leak = 1-jump*(1-cos(angle))
    if not leak.is_positive:
        raise ArithmeticError(leak)
    gen = zeros(11)
    for i in range(10):
        gen[i,(i+1)%10],gen[i,10],gen[i,i] = jump,leak,-jump-leak
    C,S = [Matrix([func(i*angle) for i in range(10)]+[0]) for func in (cos,sin)]
    for error in [gen*C+C+3*S,gen*S+S-3*C,gen*Matrix.ones(11,1)]:
        for entry in error:
            equal(simplify(trigsimp(entry)),0)
    v = symbols('v')
    # Two-point mixture of exponentials with means 1/2 and v.
    p = (v-1)/(v-Rational(1,2))
    equal(p/2+(1-p)*v,1)
    equal(p/2+2*(1-p)*v**2-1,v)
    print("PASS: exact ten-state ring with exit and variance mixture")


if __name__ == '__main__':
    passages()
    reversible()
    resets()
    modes()
