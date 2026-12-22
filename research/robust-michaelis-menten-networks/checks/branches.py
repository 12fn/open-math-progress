"""Obtain moments by differentiating the product-time Laplace transform."""
from sympy import Matrix, symbols, diff, cancel, eye

x,a,b,c,h,f,g,k = symbols("x a b c h f g k", positive=True)
z = symbols("z")
unit = dict.fromkeys((a,b,c,h,f,g,k), 1)
for bound in (False, True):
    # First three rows refer to S, B and C. Add D only for delayed release.
    M = Matrix([[a+f*x,-a,0],[-b,b+c*x,-c*x],[0,-h,h]])
    if bound:
        M = M.row_join(Matrix([-f*x,0,0])).col_join(Matrix([[-g,0,0,g+k]]))
    flux = M * Matrix([1]*M.rows)
    transform = cancel((M+z*eye(M.rows)).inv()[0,:].dot(flux))
    assert cancel(transform.subs(z,0)) == 1
    m = -diff(transform,z).subs(z,0)
    scaled = cancel(x**2*(diff(transform,z,2).subs(z,0)-m**2))
    factor = (g+k)/k if bound else 1
    expected = factor*(a*c/(b*f*h)+(1+a/b)/(f*x)) + (1/k if bound else 0)
    assert cancel(m-expected) == 0
    assert cancel(scaled.as_poly(x).nth(3) - 2*a*c**2*factor/(b**2*f*h**2)) == 0
    value = scaled.subs(unit).expand()
    assert value == (4*x**3+19*x**2+24*x+16 if bound else 2*x**3+7*x**2+6*x+4)
    print(M.rows, "states: mean and cubic coefficient verified, unit scaled noise =",value)
