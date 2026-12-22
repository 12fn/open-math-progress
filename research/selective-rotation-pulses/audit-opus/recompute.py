from common import *
rng=np.random.default_rng(1)
d,phi=.2,pi/300
print("example: constant %.12f four %.12f two %.12f Fgate %.12f"%(const_brute(phi,d),sum(t for _,t in four(phi,d)),sum(t for _,t in two(phi,d)),Fgate(phi,d)))
print(" four pulses",four(phi,d)[:2]); print(" two pieces",two(phi,d))
for nm,p in (("const",[(phi/tau(phi,d),tau(phi,d))]),("four",four(phi,d)),("two",two(phi,d))): print(" ODE gate error",nm,gate_error(p,phi,d)," lift(det) scalar %.6f, area/2pi %.6f"%(qword(p,d)[0],sum(u*t for u,t in p)/2/pi))
print("random points in the rectangle"); worst=0
for i in range(2000):
    d=rng.uniform(.18,.21);phi=rng.uniform(1e-6,pi/200)
    p4,p2=four(phi,d),two(phi,d);T4=sum(t for _,t in p4);T2=sum(t for _,t in p2);c=const_brute(phi,d,8,8)
    assert abs(c-tau(phi,d))<1e-9 and T2<T4<c and abs(T2-Fgate(phi,d))<1e-9
    assert all(abs(u)<=1 for u,_ in p4+p2)
    worst=max(worst,gate_error(p4,phi,d,1),gate_error(p2,phi,d,1))
    if i<10: worst=max(worst,gate_error(p4,phi,d),gate_error(p2,phi,d))
print(" ok, worst gate error",worst)
print("random points, whole selective range"); worst=0;w4=wb=n4=wa=0
for i in range(3000):
    d=np.exp(rng.uniform(np.log(.03),np.log(3)));phi=rng.uniform(0,min(L_(d),2*pi))
    c=const_brute(phi,d,30,30); alt=tau(2*pi-phi,d) if 2*pi-phi<=L_(d) else 9e9   # the constant turning the other way
    assert abs(c-min(tau(phi,d),alt))<1e-8*c,(d,phi,c,tau(phi,d)); wa+=alt<tau(phi,d)
    p2=two(phi,d); worst=max(worst,gate_error(p2,phi,d,1)); assert all(abs(u)<=1+1e-12 for u,_ in p2)
    T2=sum(t for _,t in p2); wb+=T2<c-1e-9
    p4=four(phi,d)
    if p4: n4+=1; worst=max(worst,gate_error(p4,phi,d,1)); w4+=sum(t for _,t in p4)<c-1e-9; assert sum(t for _,t in p4)>=Fgate(phi,d)-1e-9
print(" worst gate error",worst,"| two-piece beats constant at",wb,"of 3000 | four-pulse exists at",n4,"beats constant at",w4,"| area phi-2pi is the fastest constant at",wa)
