"""Direct factor tests of the constructed words. Run with python3 -I brute.py."""
from pathlib import Path
import runpy
from fractions import Fraction

def forbidden(w,k,r):
    n=len(w)
    for d in range(1,n//k+1):
        for s in range(n-k*d+1):
            if w[s:s+k*d]==w[s:s+d]*k:
                return ('power',s,d)
    for d in range(1,n//r+1):
        for s in range(n-r*d+1):
            if len({w[t:t+d] for t in range(s,s+r*d,d)})==r:
                return ('antipower',s,d)
    return None

def original(r,k,extra=False):
    p=r//2
    u=('0'*(p-1)+'1')*(k-1)+'0'*(p-1)
    return ('0' if extra else '').join([u]*(r-p))

def rotated(k,p,a,span):
    root=('0'+'01'*(p//2) if p%2 else
          '01' if p==2 else '0011'+'01'*(p//2-2))
    L=(k-2)*p
    w=[]
    for t in range(1,int(span*L)):
        j=t//L
        bit=root[(t+a[j])%p]
        if t%L==0 and a[j]==a[j-1]:
            bit='1' if bit=='0' else '0'
        w.append(bit)
    return ''.join(w)

def check(w,k,r,n):
    assert len(w)==n
    f=forbidden(w,k,r)
    assert not f,(k,r,f)
    return sum((len(w)-d*m+1) for m in [k,r] for d in range(1,len(w)//m+1))

assert forbidden('101010101',4,6)==('power',0,2)
assert forbidden('00011011',5,4)==('antipower',0,2)
assert forbidden(original(6,4),4,6)[0]=='power'
assert forbidden(original(6,5,True),5,6)[0]=='power'
print('positive controls passed')
for extra in (False,True):
    count=tests=0
    for r in range(6,15):
        for k in sorted({r-1,r,r+1,15,20,25,40}):
            if extra and k<r:continue
            n=(r*r//4)*k-(1 if extra else (r+1)//2)
            tests+=check(original(r,k,extra),k,r,n)
            count+=1
    print('one extra zero at joins' if extra else 'original',count,'words',tests,'tests')
# Read only the input vectors, never call the geometric checker.
data=runpy.run_path(str(Path(__file__).with_name('certificates.py')))
count=tests=0
for (r,p,a),span in zip(data['rows'],data['spans'],strict=True):
    for k in (r,r+1,2*r):
        tests+=check(rotated(k,p,a,span),k,r,int(span*p*(k-2))-1)
        count+=1
print('phases',count,'words',tests,'tests')
# A selection from the explicit family (all phases 0), at its full span S.
for r,m in [(12,3),(16,5),(19,5),(22,5)]:
    p=r-m
    S=Fraction(r*(m-1),2*m)
    check(rotated(r,p,[0]*r,S),r,r,int(S*p*(r-2))-1)
print('explicit family 4 words')
for k in range(2,10):
    live=['']
    n=0
    while live:
        live=[v for w in live for v in (w+'0',w+'1') if not forbidden(v,k,3)]
        n+=1
    assert n==[0,0,4,9,12,12,12,14,16,18][k]
    print('exhaustive N(%d,3) ='%k,n)
