"""t>6 part of Lemma S6, crude triangle bounds with c<=4 (c>=0.49), eps<=0.01, d=1/2"""
from flint import arb,ctx
ctx.prec=80
def tot(t):  # all upper bounds, increasing polynomials times decreasing exponentials handled per cell
    c=arb(4); E=arb('0.01')
    lo,hi=t; e1=(-arb('0.49')*lo-lo*lo).exp(); e2=(-arb('0.98')*lo-lo*lo).exp(); t=hi
    E1=c*c*t/2+c+c*t*t+t**3/2+t/2; dE1=c*c/2+2*c*t+3*t*t/2+arb(1)/2; E2=c*c*t+c+(t+c)/2; dE2=c*c+arb(1)/2
    H1=c**3*t/3+c*c*t*t+2*t**4/3+t*t/4; H2=3*c*c/4+(t+c)**2/4; d1,d2=c+2*t,2*c+2*t
    R=2*c*(e1*E1+e2*E2); G2=2*c*(e1*(d1*d1+2)+e2*(d2*d2+2)); R1=2*c*(e1*(dE1+d1*E1)+e2*(dE2+d2*E2))
    h=2*c*(e1*H1+e2*(H2+(E2+E*H2)**2/2*(E*E2+E*E*H2).exp()))
    return R+G2+R1+h
S=sum((tot((arb(i)/10,arb(i+1)/10))/10 for i in range(59,500)),arb(0)); print("bound of int_{5.9}^{50} sup(|R|+|G''|+|R'|+h):",S.str(5)); assert S<arb(10)**-9
print("claimed envelope 110 t^4 e^{-.94t^2} at 6 vs mine:",(110*arb(6)**4*(-arb('.94')*36).exp()).str(4),tot((arb(6),arb('6.001'))).str(4))
print("G tail beyond 49.98 /eps, eps=.01:",(200*8*(-arb('49.98')**2).exp()).str(4))
