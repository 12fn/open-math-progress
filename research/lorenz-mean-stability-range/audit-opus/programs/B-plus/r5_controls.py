"""Referee r5. The Sturm program must fail just outside the cells / on altered inputs, with an exact bad point; and the ansatz limit at r_H for beta=8/3."""
from r3_sturm import *
from r4_points import verify
def show(nm,spec,**kw): r,inf=cell(0,spec,**kw); print('%-46s'%nm,'PROVED (unexpected)' if r else 'rejected: %s'%(inf,),flush=True)
def mod(i,**k):
    br,mr,a,c,rho=cells[i]; return (k.get('br',br),k.get('mr',mr),k.get('a',a),k.get('c',c),k.get('rho',rho))
show('cell 9, sigma<=61',mod(9,mr=(F(0),F(172,11)*F(1))))
show('cell 8, m<=17',mod(8,mr=(F(7,5),F(17))))
show('cell 6, m<=24',mod(6,mr=(F(7,5),F(24))))
show('cell 5, beta>=1/50',mod(5,br=(F(1,50),F(1,4))))
show('cell 13, beta<=800',mod(13,br=(F(306),F(800))))
show('cell 10, beta>=15 (row happens to work there)',mod(10,br=(F(15),F(75))))
show('cell 2, m<=2, beta unbounded',mod(2,mr=(F(0),F(2))))
show('cell 5, sign of rho flipped',mod(5,rho=lambda B:-r0(B)))
show('cell 10, c=+1',mod(10,c=F(1)))
show('cell 9, Theta*1.001',mod(9),theta_factor=F(1001,1000))
# exact points
for B,s,i in ((F(8,3),F(60),9),(F(8,3),F(61),9),(F(8,3),F(62),9)):
    rH=s*(s+B+3)/(s-B-1); _,_,a,c,rho=cells[i]
    good=[t for t in range(-1200,-600,2) if verify(B,s,rH,F(0),F(1),lambda B_,t=t:F(t,1000)) is True]
    print('beta=8/3 sigma=%s r=r_H: table rho'%s,verify(B,s,rH,a,c,rho),'; rho grid values that work:',len(good),(good[0],good[-1]) if good else '')
