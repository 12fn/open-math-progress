"""Independent evaluation of (19), (21), (22) for selected parameters.
No result in proof.md rests on this sample. Run with python3 -B crosscheck.py.
"""
from certify import band, S as certificate_scale

scale = 10**40

def divide(n,d,upper):
    if d <= 0:
        raise ArithmeticError
    return (n + (d-1 if upper else 0))//d

def erlang(n,a,upper):
    # Increasing in the load a and in the previous blocking probability.
    b = scale
    for j in range(1,n+1):
        t = a*b
        b = divide(t*scale,j*scale**2+t,upper)
    return b

def sample(n,fresh,gmax):
    # All loads are in units of 1/scale, including the exact input fresh.
    a,b = fresh,fresh
    for g in range(1,gmax+1):
        low,high = erlang(n,a,False),erlang(n,b,True)
        if g>1:
            # Direct interval operations on (21), and the true pooled loss.
            est_lo = fresh*scale-b*(scale-low)
            est_hi = fresh*scale-a*(scale-high)
            x = erlang(n*g,g*fresh,False)
            y = erlang(n*g,g*fresh,True)
            yield g,divide(x*fresh*scale,est_hi,False),divide(y*fresh*scale,est_lo,True)
        a,b = fresh+divide(a*low,scale,False),fresh+divide(b*high,scale,True)

def main():
    sizes = [2,3,4,5,8,12,32,64,128]
    per_cent = [100,101,110,125,150,200,400,1000]
    count = 0
    for n in sizes:
        cert = band(n,n)
        previous = 0
        for percent in per_cent:
            for g,l,r in sample(n,n*percent*(scale//100),12):
                count += 1
                if percent==100:
                    x,y = cert[g]
                    if not (l*certificate_scale >= x*scale and r*certificate_scale <= y*scale):
                        raise ArithmeticError('enclosure disagreement',n,g)
                if g==2:
                    if not (previous < l <= r < scale):
                        raise ArithmeticError('G=2',n,percent)
                    previous = r
                elif not scale < l <= r:
                    raise ArithmeticError('G>=3',n,g,percent)
    print('Direct checks passed for',count,'sample triples.')
    print('Critical-load intervals contained in certificate bounds.')
    print('On this sample R2 increases with load and stays below 1. R3 through R12 exceed 1.')

if __name__=='__main__':
    main()
