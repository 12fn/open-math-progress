"""Worst-case bounds, using exact fractions. No submitted module imports.
At each corner f, g, r denote upper bounds for 1/a, 1/b, 1/N.
All errors below are bounded upwards and capacities downwards.
"""
from fractions import Fraction as F
from graph import ROOT
from math import ceil

def margin(which,a,b,L,C):
    f,g,r=F(1,a),F(1,b),F(1,a*b)
    assert L==1<<(L.bit_length()-1) and C>=L+2
    z0=[0,4,17][which]
    eps=[0,F('0.10'),F('0.05')][which]
    if not which:
        z=f/2    # z of paper divided by a
        spread=r # upper bound on max |type-X| / N
        gap=0
        assert z<=F('0.25') and 4*z<=1
    else:
        z=(z0+F(3,2))*f+4*g
        alpha=F(5,2)
        slope=alpha*(1-f)/(1-2*f)
        gain=4-g-slope
        assert gain>0
        # Lower bound on excess for line 447 after dividing by b.
        if which==1:assert gain*z0>slope*(1+eps) and 4*gain>alpha
        else:assert gain*z0>slope*(1+eps)+alpha*a*g
        gap=(z+(1+eps)*f)/(1-2*f)+g  # delta/N
        spread=gap*(1-f if which==2 else 1)
        assert z<[None,F('.93'),F('4.63')][which]
        assert 4*z<[None,F('3.7'),19][which]
        assert gap<[None,F('1.67'),10][which]
        assert 4*z+alpha*f*gap<[None,F('4.5'),27][which]
    assert z+spread<18 and (3*z+2*(spread+z))<100
    # Scale counts use exact z/a. Rounding and omissions cost <=7 per band.
    scales=L.bit_length()-1
    fine=2*(f+z)*g
    per_end=4*z/L+fine*scales
    band=per_end+7*(1+scales)*r
    occupied=2*(per_end+r)
    odd_loss=2*(fine+r)
    assert band<F('.25') and occupied<F('.40') and odd_loss<F('.007')
    # Tuning losses, in units of N
    if not which:
        kmin=(F('.41')/13)/r-F(1,2)
        kmax=F('2.25')/11+r/2
        assert kmax<F('.205')
        limits=[(kmin,F('.12'),F('.117')),(F('.12')/r,kmax,F('.031'))]
        G=13
    else:
        kmin=b*eps/5-F(1,2)
        kmax=(eps*f+g)/3+r/2
        assert kmax<F('.01')
        limits=[(kmin,kmax,F('.19'))]
        G=5
    for lower,upper,dlim in limits:
        assert G/(2*lower)+r<dlim
        assert F(1,2)-2*dlim>odd_loss+2*upper
    assert odd_loss+kmax<F('.4')
    # Spoke errors from rounded margins
    drift=(F('.63') if which else 1)*spread+r
    assert drift<12 and drift+z<[1,3,18][which]
    K=3*C//2
    P=3*K+31
    mmin=4*b-1 if which else F(4*b-4,3)
    assert 6*P<=(mmin-1)/2
    hmin=F(2,3)-4*g/3
    hmax=F(2,3)+4*g/3
    assert F('.665')<hmin<=hmax<F('.669')
    assert 1-F('.27')-4*odd_loss>hmax and hmin>F('.66')
    # Unreserved and matching. Conservatively charge two lost quadruples.
    assert F('.004')>=2*g and 4*(F('.125')-3*r)>F('.492')
    assert F('.6')-F('.492')>g
    J=2*C+(3 if which==1 else 24)
    assert 2*(C+drift)<=J
    assert 8*(F('.064')-r)>F('.5')
    assert F('.125')-r-F('.064')>2*(2*r+16*g)
    assert F('.119')-r-32*g>J*g
    assert 4*(2*C+32)*g<F('.488')
    match=2*(g+F(4,3)*(per_end+r))
    assert match<F('.48') and match+F('.492')+g<1
    assert L+F(1,2)+3*f<=C
    # Reserved. Enough ranks for stock and each stage of transfers.
    assert 1-2*odd_loss-hmax>F('.29') and F('.27')<F('.28')
    assert 1-odd_loss-hmax-F('.29')>g
    cap=[34,47,118][which]
    lam=F('.067') if which==1 else F('.06')
    loss=F('.011') if which==1 else F('.014')
    assert 2*odd_loss<loss and 2*lam<F('.135')
    error=[2+2*r,F('3.1'),7][which]
    assert 2+drift<=error<cap*(lam-r)
    assert 4*(cap+1)*g<F('.28')
    assert F('.135')-r-lam>2*(loss+2*g)
    assert lam-r-loss-2*g>cap*g
    # Row balancing and last transfers
    assert 2*P*[1,3,18][which]/(F(b,3)-2)<F(C,2)
    assert F('.67')*K>=C
    assert hmax/6+g<F('.165')-2*r-4*odd_loss
    assert 4*(hmax/6+g)<hmin
    assert hmax/(F(1,32)-r)<22
    assert 1/(F(1,4)-g/hmin)<F('4.1')
    assert 2*(4*odd_loss+F(1,8))+r<F('.315')-3*r
    print('corner',a,b,'upper bounds in units of N (rounded here only)',
          *(round(float(x),7) for x in (z,gap,band,occupied,odd_loss,match)))

def small_boundary():
    # Section 8, b>=17. Bounds are largest at the minimum parameters.
    f=F(1,4);g=F(1,17);m=67
    assert (1-g)*14/4-F(9,4)-F(27,4)*g>0
    assert 4*F('14.5')+F('2.5')*31*f<78 and (3*F(m,8)+F(1,2))/f>100
    assert F('2.5')*(31*f+g)/(m*m)<F(1,16)
    assert (F('14.5')*f+g/m)*g/m<F(1,16)
    assert (31*f+g)/m<F(1,8)  # delta / M
    # Section 8, b<=15 and a>=100.
    assert 2+F('1.5')*15/100<=F('2.225')
    assert (F('2.225')+F(15,100))/F('.98')+1<F('3.5')
    assert F(22,3)+F('1.485')>F('2.5')*F('3.5')
    assert 4*F('2.225')+F('2.5')*F('3.5')/100<9
    assert F('2.5')*F('3.5')/11<F('.8')
    assert F('2.225')/3+F(1,11)<F('.84')
    assert F('3.5')/33<F(1,8)
    print('Section 8 infinite boundary estimates passed')

if __name__=='__main__':
    for args in [(0,2,900,8,14),(1,6,900,32,34),(2,4,2900,128,130)]:margin(*args)
    small_boundary()
