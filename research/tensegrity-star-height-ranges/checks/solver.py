"""Cross-check the algebraic solver against independent certificates."""
import json
from pathlib import Path
from fractions import Fraction as F
from heights import solve, real_field, parameters, polynomial, isolate, evaluate


def ordinary():
    count = 0
    with open(Path(__file__).with_name('bounds.json')) as f:
        data = json.load(f)
    for n,(angles,bounds) in data.items():
        n = int(n)
        for v,idx in bounds.items():
            v = int(v)
            a,b = parameters(n,v)
            for value,approx in [(a,angles[v-1]),(b,10**12 if n%2==0 else angles[-1])]:
                assert (value*10**12-approx+1).sign()==1
                assert (value*10**12-approx-1).sign()==-1
            roots = isolate(polynomial(a,b,0,0),F(1,10**10))
            if not idx:
                assert roots==[]
            else:
                (lo,hi,m), = roots
                assert idx<lo*10**6<hi*10**6<idx+1 and m==1
            count += 1
    print('OK ',count,'ordinary heights against the certificates of the earlier page')


def four():
    # sqrt(7) in the real 28th cyclotomic subfield
    R = real_field(28)
    z = R([0,1])
    rad = z*(z*z*z-3*z)*(z*z*z*z*z-5*z*z*z+5*z)
    assert not rad*rad-7 and rad.sign()>0
    r = (rad-2)*F(1,3)
    c = r*r*(1+r)
    assert not 3*r*r+4*r-1
    assert not r*r*r+2*r*r-r+2*c
    assert (c-F(21,100)**2).sign()>0
    for e in [-1,1]:
        for offset,expected in [(F(-1,1000),[1,1]),(0,[2]),(F(1,1000),[])]:
            p = polynomial(R(F(1,2)),R(1),e,c+offset)
            roots = isolate(p,F(1,100000))
            assert [m for _,_,m in roots]==expected
            if offset==0:
                (lo,hi,_), = roots
                assert (r-2*c*(1+lo)**2).sign()>0
                assert (r-2*c*(1+hi)**2).sign()<0
    print('OK  n=4 exact tangency and both sides, both offset signs')


def displayed():
    assert not solve(4,1,0,1) and not solve(6,2,1)
    assert solve(7,3,1)==solve(7,4,1)==['Prestress stable on (0.00000000, infinity)']
    assert solve(4,1,'-0.21')[:2]==[
        '0.45224626 < H1 < 0.45224627  (multiplicity 1)',
        '0.60347028 < H2 < 0.60347029  (multiplicity 1)']
    output = solve(64,1,F(1,2),square=True)
    limits = [(717296,717298),(49952729,49952730),(101309737,101309738),(1192615234,1192615235)]
    assert len(output)==5
    for line,(l,r) in zip(output[:4],limits,strict=True):
        values = line.split()
        assert F(values[0])*10**8==l and F(values[4])*10**8==r
    print('OK  excluded inputs, reflection and displayed height brackets')


if __name__=='__main__':
    ordinary()
    four()
    displayed()

