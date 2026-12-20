"""Check the arithmetic margins of the parameter choices of proof section 4.

All bounds use lower endpoints in denominators. z/a is bounded even when a
is unbounded. Every comparison uses integers or exact rational numbers.
"""
from fractions import Fraction as F

def verify(kind,b,a,L,C,Z):
    def need(t):
        if not t:raise ValueError("insufficient margin for range "+str(kind))
    need(2**(L.bit_length()-1)==L and C>=L+2 and C%2==0)
    N=a*b
    z_over_a=F(1,2*a) if kind==0 else (Z+F(3,2))/a+F(4,b)
    delta=F(0)
    eps=F(1,10) if kind==1 else F(1,20)
    if kind:
        f=F(1,a)
        delta=(z_over_a+(1+eps)*f)/(1-2*f)+F(1,b)
        # alpha*(1-f)*delta upper bound, work in units of b
        scale=F(5,2)*(1-f)/(1-2*f)
        gain=4-F(1,b)-scale
        need(gain>0)
        if kind==1:
            need(4*gain>=F(5,2) and Z*gain>=scale*(1+eps))
        else:
            need(Z*gain>=scale*(1+eps)+F(5,2)*a/b)
    need(z_over_a<=[F(1,4),F('.93'),F('4.63')][kind])
    m_z=4*z_over_a
    need(m_z<=[1,F('3.7'),19][kind] and delta<=[0,F('1.67'),10][kind])
    high=[1,F('4.5'),27][kind]
    need(m_z+F(5,2)*delta/a<=high)
    steps=L.bit_length()-1
    smallsteps=2*(2*F(1,a)+2*z_over_a)/b
    bands=m_z/L+smallsteps*steps/2
    need(bands+F(7*(1+steps),N)<F('.25'))
    need(2*bands+F(2,N)<F('.40'))
    need(smallsteps+F(2,N)<F('.007'))
    if kind==0:
        k=F('.41')*N/13-F(1,2)
        need(k>15 and F('2.25')/11+F(1,2*N)<F('.205'))
        need(F(13,2)/k+F(1,N)<F('.117'))
        need(F(13,2)/(F('.12')*N)+F(1,N)<F('.031'))
    else:
        k=b*eps/5-F(1,2)
        need(k>7 and (eps/a+F(1,b))/3+F(1,2*N)<F('.01'))
        need(F(5,2)/k+F(1,N)<F('.19'))
    P=3*(3*C//2)+31
    need(6*P<=(F(4*b-4,3)-1)/2 if not kind else 6*P<=2*b-1)
    need(F(2,3)-F(4,3*b)>F('.665') and F(2,3)+F(4,3*b)<F('.669'))
    need(4*(F('.125')-F(3,N))>F('.492'))
    need(F('.004')*b>=2)
    need(F('.5')-2*F('.117')>F('.007')+2*F('.12'))
    need(F('.5')-2*F('.031')>F('.007')+2*F('.205'))
    need(F('.5')-2*F('.19')>F('.007')+2*F('.01'))
    full=2*C+(3 if kind==1 else 24)
    need(F('.119')-F(1,N)-F(32,b)>F(full,b))
    need(4*(2*C+32)<F('.48')*b)
    need(F('.125')-F('.064')-F(5,N)>F(32,b))
    need(8*(F('.064')-F(1,N))>=F('.5'))
    cap=[34,47,118][kind]
    width=F('.067') if kind==1 else F('.06')
    loss=F('.011') if kind==1 else F('.014')
    if kind==1:
        need(smallsteps+F(2,N)<loss/2)
        need(F('.63')*F('1.67')+F(1,N)<F('1.1'))
    used=2
    need(2*width<=F(".135"))
    need(cap*(width-F(1,N))>=[2+F(2,N),F('3.1'),7][kind])
    need(F('.63')*F('.75')*10+F(1,N)<5)
    need(4*(cap+1)<F('.28')*b)
    need(width-F(1,N)-loss-F(used,b)>F(cap,b))
    need(F('.135')-width-F(1,N)>2*(loss+F(used,b)))
    occupied=2*((bands+F(1,N))*F(4,3)+F(1,b))
    need(occupied<F('.48'))
    need(2*P*[1,3,18][kind]/(F(b,3)-2)<F(C,2))
    need(F('.67')*(3*C//2)>=C)
    need(F('.669')/6+F(1,b)<F('.165')-F(2,N)-F('.028'))
    need(4*(F('.669')/6+F(1,b))<F('.665'))
    need(F('.669')<22*(F(1,32)-F(1,N)))
    need(F('4.1')*(F(1,4)-1/(F('.665')*b))>1)
    need(2*(F('.028')+F(1,8))+F(4,N)<F('.315'))

def run():
    verify(0,900,2,8,14,0)
    verify(1,900,6,32,34,4)
    verify(2,2900,4,128,130,17)
    try:verify(1,800,6,32,34,4)
    except ValueError:pass
    else:raise RuntimeError('threshold mutation accepted')
    print('Verified the margin calculations in section 4.')

if __name__=='__main__':run()
