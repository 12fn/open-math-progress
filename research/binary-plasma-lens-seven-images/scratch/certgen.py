import sympy as s,json
u,v=s.symbols('u v')
r=v+78
A=400*v**3-33129*v**2+2932800*v-2433600
M=36*v*(108329*v**2+1232400*v+71791200)
Y=4000*r**2+323**2*v**2
Q=400*M**2-400*(36+v)*M*A*r+36*Y*A**2
P=-s.expand(Q)/351
print(P)
S=M**2*(v**3-11856*v+24336)+M*A*r*(5928*v**2+206856*v)-2190240*v*(A*r)**2
print(s.expand(S))
l,h,g=s.gcdex(P,S,v)
den=s.ilcm(*(s.denom(t) for t in s.Poly(l,v).all_coeffs()+s.Poly(h,v).all_coeffs()))
def co(f):return list(map(int,s.Poly(f,v).all_coeffs()[::-1]))
obj=dict(cuts=['2','11/4','3','8','20','25','34','55'],P=co(P),S=co(S),l=co(l*den),h=co(h*den),den=int(den),disc0=[64,48,7],disc1=[119,322,59],strip=['1/2', '6/5', '23/10', '7/2', '83/20', '6'])
print(obj)
open('candidate-generated.json','w').write(json.dumps(obj,indent=2)+'\n')
