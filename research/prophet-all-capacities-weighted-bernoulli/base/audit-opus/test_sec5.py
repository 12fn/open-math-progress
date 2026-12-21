# audit2: random tests of (8), (9) and (7) on arbitrary Bernoulli sums (incl. large probabilities)
import math, random
C_STAR = 1.459352565957641558619765228405508214689
def pb(ps):
    pm=[1.0]
    for p in ps:
        new=[0.0]*(len(pm)+1)
        for k,m in enumerate(pm): new[k]+=m*(1-p); new[k+1]+=m*p
        pm=new
    return pm+[0.0]*4
def d(pm,j=3): return sum(m*max(j-k,0) for k,m in enumerate(pm))
rng=random.Random(3); worst={'8a':-9,'8b':-9,'8c':-9,'9':-9,'7':-9}
for it in range(200000):
    px=[rng.random()**rng.choice([0.3,1,3]) for _ in range(rng.randint(0,6))]
    py=[rng.random()**rng.choice([0.3,1,3]) for _ in range(rng.randint(0,6))]
    px=[min(p,0.999) for p in px]; py=[min(p,0.999) for p in py]
    X=pb(px); XY=pb(px+py); Y=pb(py)
    z,v,r=X[0],X[1],Y[0]; x=-math.log(z); y=-math.log(r); l=x+y
    D=lambda t: math.exp(-t)*(3+2*t+t*t/2)
    worst['8a']=max(worst['8a'], x*z-v)
    worst['8b']=max(worst['8b'], z*(3+x+x*x/2)+v-d(X))
    worst['8c']=max(worst['8c'], D(l)-d(XY))
    worst['9']=max(worst['9'], r*(d(X)+y*(2*z+v)+y*y*z/2)-d(XY))
    T=z*(2*C_STAR-d(X))+v*r*(C_STAR-d(XY))
    worst['7']=max(worst['7'], T-(3*C_STAR-4))
print('max violation (must be <= ~1e-15):', worst)
