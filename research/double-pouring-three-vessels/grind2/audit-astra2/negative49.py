"""Neighboring starts must fail. Check the reported targets against actual pours."""
from fixed import check
from literal import gap
from functools import cache
from subprocess import check_output

@cache
def path(k,m,j,w):
    d=1<<k
    if not 0<=w<=d*((1<<j)-1):return None
    if not j and not k:return ()
    if k:
        bit=m>>(k-1)
        tail=path(k-1,m%(d//2),j,w-bit*(d//2)*((1<<j)-1))
        if tail is not None:return ((2 if bit else 1,1 if bit else 2),)+tail
    if j:
        for eps in (0,1):
            u=w-eps*d
            if u%2:continue
            tail=path(k,m,j-1,u//2)
            if tail is not None:return ((0,1 if eps else 2),)+tail

def test():
    n=gap<<11
    inputs=''
    for shift in (-1,1,2,-2,3,-3):
        b=14874854351257+shift
        inputs+=f'48 {n} 512 {b}\n'
        try:list(check(n,512,b,48))
        except AssertionError as error:
            k,m,j,w,y=error.args[0]
        else:raise AssertionError
        x=512<<j
        for v in (b,n-512-b):
            if (v<<k)-m*(n-x)-512*w==y:break
        else:raise AssertionError
        st=[512,v,n-512-v]
        for i,h in path(k,m,j,w):
            assert 0<st[i]<st[h]
            st[h]-=st[i];st[i]*=2
        assert st[:2]==[x,y] and (st[1]==st[0] or st[1]==st[2]) and k+j<=48
        print('b shift',shift,'tie at depth',k+j,st)
    result=check_output(['./actual'],input=inputs,text=True)
    assert result.split()==['0']*6
if __name__=='__main__':
    test()
