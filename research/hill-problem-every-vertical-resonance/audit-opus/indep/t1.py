from hk import *
for h in ['0.05','0.2','0.425','0.6','0.66044938','0.75','1.309','1.3125','1.317']:
    e=e_of_h(L(h)); F,M=FM(e); md=modes(e,M)
    J=np.diag([1,-1,-1,1]).astype(L)
    A,B,C=ABC(e,M,md); D=weights(e,md)
    u=[float(np.arccos(m[0])/(2*pi)) for m in md]
    print(h,'e',float(e),'uw',u,'ABC',*(float(x) for x in (A,B,C)),'det',float(4*A*C-B*B),'D',*map(float,D),'s1s2',float(2*A*D[1]-B*D[0]),float(2*C*D[0]-B*D[1]),flush=True)
