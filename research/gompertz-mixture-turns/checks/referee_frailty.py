"""General frailty laws, end of section 3 of proof.md: rises (1) and falls (-1) of the rate zE and of y F(y)/J(y).
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import mpmath as mp
mp.mp.dps=30
def pat(v,tol=mp.mpf(10)**-15):
    s=[]
    for a,b in zip(v,v[1:]):
        if abs(b-a)>tol*abs(a):
            d=1 if b>a else -1
            if not s or s[-1]!=d: s.append(d)
    return s
seen=0
def rep(name,M,F,J,c,top,wq,wr):
    global seen
    z=[mp.mpf(10)**(mp.mpf(k)/25) for k in range(-75,75)]
    r=[-x*mp.diff(M,x)/M(x) for x in z]
    y=[c+(top-c)*mp.mpf(10)**(mp.mpf(k)/30) for k in range(-90,60)]
    q=[t*F(t)/J(t) for t in y]
    assert all(mp.isfinite(x) for x in r+q), "a value is not a number"
    assert pat(q)==wq and pat(r)==wr, "pattern of "+name
    assert len(pat(r))<=len(pat(q)), "Theorem A for frailty laws"; seen+=1
    print(name,'| yF/J pattern in y',pat(q),'| rate pattern in z',pat(r))
for k in (mp.mpf('0.3'),1,5): rep('gamma shape %s'%k,lambda z:(1+z)**-k,lambda y:mp.gammainc(k,0,y,regularized=True),lambda y:y*mp.gammainc(k,0,y,regularized=True)-k*mp.gammainc(k+1,0,y,regularized=True),mp.mpf(0),mp.mpf(k),[-1],[1])
for a,b in ((0,1),(1,3),(1,1000)):
    F=lambda y:min((y-a)/mp.mpf(b-a),1); J=lambda y:(y-a)**2/mp.mpf(2*(b-a)) if y<=b else y-mp.mpf(a+b)/2
    rep('uniform[%s,%s]'%(a,b),lambda z:(mp.exp(-a*z)-mp.exp(-b*z))/(z*(b-a)),F,J,mp.mpf(a),mp.mpf(b),[-1],[1])
for t2,p2 in ((2,.5),(2,.999),(20,.5),(20,.99)):
    p1=1-p2; rep('two points 1,%s p2=%s'%(t2,p2),lambda z:p1*mp.exp(-z)+p2*mp.exp(-t2*z),lambda y:p1+(p2 if y>=t2 else 0),lambda y:p1*(y-1)+p2*max(y-t2,0),mp.mpf(1),mp.mpf(t2),[-1,1,-1],[1] if (t2,p2)==(2,.5) else [1,-1,1])
# two gammas mixed (the condition fails), and share with theta=0
rep('0.05*Gamma(20)+0.95*Gamma(20)*40',lambda z:.05*(1+z)**-20+.95*(1+40*z)**-20,lambda y:.05*mp.gammainc(20,0,y,regularized=True)+.95*mp.gammainc(20,0,y/40,regularized=True),lambda y:.05*(y*mp.gammainc(20,0,y,regularized=True)-20*mp.gammainc(21,0,y,regularized=True))+.95*(y*mp.gammainc(20,0,y/40,regularized=True)-800*mp.gammainc(21,0,y/40,regularized=True)),mp.mpf(0),mp.mpf(20),[-1,1,-1],[1,-1,1])
rep('atom at 0 (0.1) + 0.9 exp(1)',lambda z:mp.mpf('.1')+mp.mpf('.9')/(1+z),lambda y:mp.mpf('.1')+mp.mpf('.9')*(1-mp.exp(-y)),lambda y:mp.mpf('.1')*y+mp.mpf('.9')*(y-1+mp.exp(-y)),mp.mpf(0),mp.mpf(1),[1,-1],[1,-1])
assert seen == 12, "not every law was tested"
print("referee_frailty: PASSED")
