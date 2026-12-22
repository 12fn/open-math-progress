# Same-cost mirror of the section 3 construction: L=1-x^2, S=(0,(1-2x^2)/b), t_sigma=(-sigma x,-b); plus path statistics
from sympy import *
x=symbols('x',positive=True); b=sqrt(1-x**2); L=1-x**2; S=(1-2*x**2)/b; a=x**3
for s in(1,-1):
    t=(-s*x,-b); q=1+s*a*t[0]+b*t[1]
    print([simplify(v) for v in(q-L**2-L*S*t[1], -s*a+(L-1)*t[0], (S-b+(L-1)*t[1])+x**4/b, b**2*(L**2-S**2)-x**2*(1-x**2-x**4))])
import math
for X in(.2,.1,.02):
    B=math.sqrt(1-X*X); e=math.hypot(X**3,B); p=7378*(1+e); k=1e3*math.sqrt(398600/p)
    pr=1/((1+X*X)**2+(1+X*X)/B); mi=1/((1-X*X)**2+(1-X*X)*(1-2*X*X)/B); z=1-X**3
    print("x",X,"e",round(e,6),"endpoint ra km",round(p/(1-e)),"rp: endpoint 7378, printed",round(p*pr),"mirror",round(p*mi),"simple m/s",round(2*(math.sqrt(z)-z)*k,3),"construction m/s",round(2*X**4/B*k,3),"ratio",round((math.sqrt(z)-z)*B/X**4,3))
