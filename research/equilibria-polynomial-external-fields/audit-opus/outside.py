import sympy as sp, random
from fractions import Fraction as Fr
exec(open("special.py").read().split("x1, y1 =")[0])
es2 = [Fr(3, 2), Fr(5, 2)]; S = [(3, 5), (7, 11)]
(a1, b1), (a2, b2) = S
case("OUTSIDE d3: l=1 at both sites (w^3,w^2 coeffs vanish on sites)", es2, S, [2, 3], z**3 + (z - a1)*(z - a2)*w*w + w + 4*z*w, w**3 + 5*z*z*w + z*z + 2)
case("OUTSIDE d3: l=0,h=0 (F(a,w),G(z,b) const)", [Fr(2)], [(3, 5)], [2], z**3 + (z - 3)*(w**2 + z*w) + 1, w**3 + (w - 5)*(z**2 + z*w) + 2)
case("OUTSIDE d2: h=0", es2, S, [2, 3], z*z + w*w + z, (w - b1)*(w - b2)*0 + w*w + 3*(w - b1)*(w - b2)*0 + (w-b1)*(w-b2) + z*w*0 + (w-b1)*z*(w-b2)*0 + 1 + w*z*0)
