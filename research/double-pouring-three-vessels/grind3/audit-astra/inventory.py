"""Independent band inventory, complete complement checks on the supplied
keys, raw tests of old-family coverage on samples, replay log comparison."""
from cases import *
import re,sys,subprocess
from collections import Counter

def counts():
    return {int(k):(int(num.replace(',','')),int(sup.replace(',',''))) for k,num,sup in
            re.findall(r'^\| (\d+) \| ([\d,]+) \| ([\d,]+) \|$',(root/'proof.md').read_text(),flags=re.M)}
def band(K):
    hi=28*(1<<K)//5
    lo=(5<<K) if K<42 else (hi//2)*2-2**36
    return lo,hi

def odd_primes():
    m=1<<22
    sieve=bytearray(b'\x01')*m
    for p in range(3,1<<11,2):
        if sieve[p]:
            start=p*p
            sieve[start::2*p]=bytes(len(sieve[start::2*p]))
    return [p for p in range(3,m,2) if sieve[p]]

def check():
    expected=counts();assert set(expected)==set(range(38,53))
    assert [(k,c[0]) for k,c in sorted(expected.items())]==table('audit-astra/counts.log')
    # All of the old exclusions come from the already refereed grind2.
    base=root.parent/'grind2'
    exe=Path.cwd()/'submitted-G'
    subprocess.run(['g++','-std=c++20','-O3','-pthread',base/'check_chains.cpp','-o',exe],check=True)
    families=''.join((base/path).read_text() for path in ['chains.txt','more.txt','last.txt'])
    lists=subprocess.check_output([exe,'--band'],input=families,text=True)
    old=defaultdict(list)
    nr=0
    for f,res in zip(families.splitlines(),lists.splitlines(),strict=True):
        left,right,a,p,d=map(int,f.split())
        n,*r=map(int,res.split())
        assert n and len(r)==2*n
        cond=list(zip(r[::2],r[1::2]))
        assert cond==sorted(set(cond)) and all(1<h<=2048 and h%2 and 0<=b<h for h,b in cond)
        for i in range(left,right):old[i].append((a,p,d,cond))
        nr+=1
    assert nr==4381 and min(map(len,old.values()))>=64 and len(old)==6000
    ps=odd_primes()
    assert all(5*(1<<38)>p for p in ps)
    data=defaultdict(dict)
    for name in ['b%d.txt'%k for k in range(38,42)]+['upper.txt']:
        for B,q,a,p,d in table(name):
            K=B.bit_length()-1
            assert B==1<<K and name==('b%d.txt'%K if K<42 else 'upper.txt')
            left,right=band(K)
            assert left<q<=right and q%2 and q not in data[K]
            assert 3<=a<=511 and a%2 and gcd(a,q)==1 and 0<p<d<=1<<22
            assert 0<2*((a*p)%d)<=d and ((a*p)%d)*q>a*d
            assert d%2**17 and any(2**16*(2**j-1)%d==0 for j in range(1,11))
            data[K][q]=(a,p,d)
    assert sorted(data)==list(range(38,53))
    rng=Random(3627580)
    def covered(B,q):
        # Compare individual residues of nu. No table masks or grouped tests.
        i,rem=divmod(10000*q,B)
        assert rem
        for a,p,d,pairs in old[i]:
            if not any((q-B*b)%h==0 for h,b in pairs):
                assert gcd(q,a)==1
                return True
        return False
    for K,extras in sorted(data.items()):
        B=1<<K
        assert len(extras)==expected[K][1]
        limit=(1<<22 if K<42 else 1<<18)
        divisors=[p for p in ps if p<limit]
        # Trial division for every listed key. In later strips this means
        # checking membership in the exact truncated sieve.
        for q in extras:
            assert all(q%p for p in divisors)
            assert not covered(B,q)
        left,right=band(K)
        # Include candidates at both boundaries in addition to random ones.
        sample=[rng.randrange(left+1,right+1,2) for _ in range(500)]
        sample+=list(range(left+1,left+201,2))+list(range((right-1)|1,right-200,-2))
        checked=0
        for q in sample:
            if all(q%p for p in divisors):
                assert covered(B,q)==(q not in extras)
                checked+=1
        print(K,len(extras),'keys,',checked,'additional survivor tests',flush=True)
def replay():
    expected=counts()
    logs=Path('bands.log').read_text()
    matches=re.findall(r'M-e = (\d+), (\d+) (?:primes|sieve survivors), (\d+) requiring the supplement',logs)
    assert [(int(k),(int(n),int(s))) for k,n,s in matches]==sorted(expected.items())
    assert logs.count('Verified supplementary rows against the prime keys')==5
    assert logs.count('Rejected mutation')==10
    assert logs.count('chain collision')==5 and logs.count('uncovered prime')==5
    assert 'Traceback' not in logs
    rest=Path('rest.log').read_text()
    for message in ['Verified 19305 choices with 39 listed exceptions','Verified 35490 choices with 56 listed exceptions','Verified uniform chain and 35 valuation-ten rows','Verified 1164 rows','Verified 1469 rows','Verified numerical margins and affine row counts']:
        assert message in rest
    assert rest.count('Verified all affine exclusions')==2
    assert rest.count('Rejected ')==15 and 'Traceback' not in rest
    print('Replay matches the paper, all 15 bands and all controls')
if __name__=='__main__':
    if 'logs' in sys.argv:replay()
    else:check()
