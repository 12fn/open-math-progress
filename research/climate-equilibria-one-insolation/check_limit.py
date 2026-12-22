"""Verify the parameter selection and transversality for the infinite family."""
import json,sys
from bounds import box,I,require,B,D,coast,modes,K,P,ice,sea,sun,check_forcing

ec,dec,hc,dhc = modes(coast)

def ocean(r,q):
    e,de,h,dh = modes(r)
    p,dp = P(r,q)
    v = ice*dp+(-10+203/B-ice*p)*dh/h
    def transport(y,w):
        a = (w*h-y*dh)*(1-r*r)/K
        b = (y*de-w*e)*(1-r*r)/K
        return a*ec+b*hc,a*dec+b*dhc
    u,w = transport(-10+203/B-sea*p,v-sea*dp)
    pc,dpc = P(coast,q)
    g,j = 1-203/B+sea*pc+u,sea*dpc+w
    gr,jr = transport(-v,(sea-ice)*q*sun(r)/(D*(1-r*r))-v*dh/h)
    return g,j,gr,jr

def check(data):
    check_forcing()
    a,b = map(box,data)
    require(box('.61163').hi <= a.lo and a.hi < b.lo and
            b.hi <= box('.61164').lo,'sea bracket')
    r = I(a.lo,b.hi)
    q0,q1 = box('297.38'),box('297.41')
    require(ocean(r,q0)[0].lo>0 and ocean(r,q1)[0].hi<0,'forcing bracket')
    _,_,gr,jr = ocean(r,I(q0.lo,q1.hi))
    require(gr.lo>0 and jr.lo>0,'transversality')
    # J_c is affine in Q, so a unit difference equals the partial.
    require((ocean(r,298)[1]-ocean(r,297)[1]).lo>0,'slope dependence')
    for x,sign in [(a,-1),(b,1)]:
        g0 = ocean(x,q0)[0]
        g1 = ocean(x,q1)[0]
        q = q0+(q1-q0)*g0/(g0-g1)
        require((sign*ocean(x,q)[1]).lo>0,'slope bracket')
    print('PASS: limiting ocean, Q in (297.38,297.41), derivative signs')

if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'limit.json') as f:
        check(json.load(f))
