import sys, json, math
sys.path.insert(0,"..")
from engine import Board, reach_check
from construct import build, layout
bad=0
for e in list(range(0,141))+[200,257,300,500,777,1024,2000]:
    rows=build(e); b=Board(rows)
    s=len(rows)
    bound = None if e==0 else math.isqrt(53*(e-1)) + (math.isqrt(53*(e-1))**2 < 53*(e-1)) + 21
    lb = math.isqrt(e+4) + (math.isqrt(e+4)**2 < e+4)
    ok = b.legal(0,0) and b.counts['X']==b.counts['O'] and (bound is None or s<=bound) and s>=lb
    r = reach_check(b)[0] if s<=110 else "skip(heredity)"
    if not ok or r is False: bad+=1; print("BAD",e)
    if e in (0,1,2,5,10,35,128,140,1024,2000): print(e,"side",s,"bound",bound,"legal+balanced",ok,"reach",r,flush=True)
# pure arithmetic for the layout over a large range, own re-derivation of counts
for e in range(2,300001):
    n=e-1; s,k,r=layout(n)
    t=math.isqrt(53*n); t+= t*t<53*n
    assert s in (t+20,t+21) and k>=2 and 8+6*r<s and 8*k+7<=s and (r-1)*k<n<=r*k
    x = (7*s-20) + 19*n+3+7*(r-1)
    h=5*n+5; L=(s*s-h)//2 - x
    assert (s*s-h)%2==0 and 0<=L<=(s-8-6*r)*s, e
print("bad",bad,"arith ok to e=300000")
