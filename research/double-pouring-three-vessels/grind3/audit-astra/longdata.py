"""Prepare only independent data for long.cpp."""
from powers import critical, origin
from cases import *
import sys
for e,name in [(11,'eleven'),(12,'twelve')]:
    a=2**(e-2)
    sp={row[:2]:row[2:] for row in table('special'+('12' if e==12 else '')+'.txt')}
    got={(1,1)}
    for l in range(1,e-1):
        got.update((u,v) for _,u,v in origin[l] if v&-v==v)
        assert {F(u,v) for u,v in got}=={F(u,2**(l-1)) for u in range(1,2**(l-1)+1)}
    for Q,mu,*choices in table(name+'.txt'):
        print(e,Q,mu,*sp.get((Q,mu),(0,0)),len(choices)//2)
        for C,h in zip(choices[::2],choices[1::2]):
            r=((4*C*Q+h)//5*pow(Q,-1,a))%a
            flag=any((4*d*Q+2*t*h-10*bias)*d<=0 for d,t,bias in critical(e,C,r))
            print(C,h,int(flag))
