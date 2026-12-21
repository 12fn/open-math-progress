import sympy as sp, random
from fractions import Fraction as Fr
exec(open("special.py").read().split("x1, y1 =")[0])
es2 = [Fr(3, 2), Fr(5, 2)]; S = [(3, 5), (7, 11)]
(a1, b1), (a2, b2) = S
case("OUTSIDE d3: l=0 (F(a_i,w) const), h=2", es2, S, [2, 3], z**3 + (z - a1)*(z - a2)*w + 2*z + 1, w**3 + z*z + z*w + 3)
case("OUTSIDE d3: l=1, h=1", [Fr(2), Fr(3,2)], S, [2, 3], z**3 + (z - a1)*(z - a2)*w + w + 1, w**3 + (w - b1)*(w - b2)*z + z + 2)
