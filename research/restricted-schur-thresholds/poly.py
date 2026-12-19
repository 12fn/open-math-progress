"""Expand the doubled differences in proof.md in nonnegative coordinates.
A dictionary key is the triple of exponents of x,y,z in that order.
"""
class P(dict):
    def __add__(x,y):
        z=P(x)
        for i,t in p(y).items():z[i]=z.get(i,0)+t
        return z
    __radd__=__add__
    def __neg__(x):return x*(-1)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        z=P()
        for i,t in x.items():
            for a,b in p(y).items():
                e=tuple(i0+a0 for i0,a0 in zip(i,a))
                z[e]=z.get(e,0)+t*b
        return z
    __rmul__=__mul__
def p(x):return x if isinstance(x,P) else P({(0,0,0):x})
def c(x):return x*(x-1)
def gaps(u,v,w):
    # c, A, N, d, b, y and t encode twice C, A, N, H, B, L and V.
    s=P({(1,0,0):1})+u;j=P({(0,1,0):1})+v;m=P({(0,0,1):1})+w
    if v==1:j=p(1)
    l=s+j;k=l+m;A=2*k+c(l);N=k*A+c(l)+A-2*l
    d=A+2*k*s-2;b=s*(2*l+s-1)+2*m*l
    if v==1:return [N-2*d-b-4*l-2]
    y=N-2*d+2;t=y-b+c(j)
    # 2T >= t/j
    return [t-j*(2*(1+l+s)+4*(j-1+l-2)+5+(j-1)),y-4*k*l-c(l),(k-j)*t-j*(2*k*j+c(l)-c(j)+b)]
if __name__=="__main__":
    import json
    anchors=[(s,7-s,1) for s in range(1,7)]+[(1,3,4),(2,2,4),(2,1,4),(1,2,1),(2,1,1)]
    cert={','.join(map(str,a)):[[[*e,t] for e,t in sorted(g.items()) if t] for g in gaps(*a)] for a in anchors}
    with open('cert/polynomials.json','w') as f:json.dump(cert,f,indent=1)
