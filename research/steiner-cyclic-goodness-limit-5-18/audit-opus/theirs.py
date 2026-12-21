import sys; sys.path.insert(0,'..')
from construct import verify
from design import starters
from endpoints import positions
# positions(s) is a (hooked) Skolem sequence?
for s in range(1,3001):
    P=positions(s); assert len(P)==s
    assert sorted(b-a for a,b in P)==list(range(1,s+1)),s
    used=sorted(x for p in P for x in p)
    exp=list(range(1,2*s+1)) if s%4 in (0,1) else list(range(1,2*s))+[2*s+1]
    assert used==exp,s
print('positions(s) valid Skolem/hooked Skolem for s<=3000')
lo_slack=[]
for v in range(37,18*9+18):
    if v%6 not in (1,3): continue
    k,orb=starters(v)
    full=[r for n,r in orb if n==v]; short=[r for n,r in orb if n!=v]
    assert len(short)==(1 if v%3==0 else 0)
    sts,good=verify(v,k,full,bool(short))
    U=(5*v+19)//18
    print(v, v%18, 'k=',k,'U=',U,'STS',sts,'good',good, 'k>=U-2',k>=U-2)
    assert sts and good and k>=U-2
