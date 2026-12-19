"""Check threshold arithmetic by maximizing actual block sums over s.
Output CSV for l through 100. Compare with threshold.py as a black box only
after the independent calculations. Run with python3 -B boundaries.py.
"""
import csv
from pathlib import Path
import subprocess, sys
from exact import validate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def N(l,k):
    return k*k + (((l+1)*(l-2))//2 + 2)*k + l*(l-2)

def series(a, count):
    return count*(a+a+count-1)//2

def endpoints(l,k,s):
    x = series(s+1,l) + (s+1)*(k-l)
    y = series(1,s) + series(x,l-s) + k-l
    return x,y

def best(l,k):
    # Y(s) has second difference -2(k-1). Locate the leftmost maximizer.
    a,b = 1,l-1
    while a < b:
        mid = (a+b)//2
        if endpoints(l,k,mid)[1] < endpoints(l,k,mid+1)[1]:
            a = mid+1
        else:
            b = mid
    x,y = endpoints(l,k,a)
    return y-N(l,k),a,x,y

def threshold(l):
    a = l + int(l >= 5)
    b = 2*l
    while best(l,b)[0]>0:
        b *= 2
    while a < b:
        mid = (a+b)//2
        if best(l,mid)[0]>0:
            a = mid+1
        else:
            b = mid
    return a

def witness(l,k):
    n = N(l,k)
    if l==k and k>=5:
        s = 1
        x,y = endpoints(l,k,s)
        w = y
    else:
        gap,s,x,y = best(l,k)
        assert gap > 0
        w = n+1
    # B=[1,s] or [x,w-1], R=[s+1,x-1] or [w,n].
    assert 0 < s < l and s+l < x and x+l-s <= w <= n+1
    # Test all four extrema against actual colour boundaries.
    low = list(range(s+1,x))
    assert sum(low[:l]) + min(low)*(k-l) >= x
    assert w > n or sum(low[-l:]) + max(low)*(k-l) < w
    assert w + sum(low[:l-1]) + min(low)*(k-l) > n
    assert sum(range(1,s+1))+sum(range(x,x+l-s))+(k-l) == y >= w
    return s,x,w,y

def main():
    if not __debug__: raise RuntimeError('Use normal Python, assertions required')
    small = dict(tuple(map(int,line.split())) for line in (ROOT/'cert/starts.txt').read_text().splitlines())
    big = {l:threshold(l) for l in range(3,2049)}
    assert small == {l:big[l] for l in range(3,101)}
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['ell','K','max_gap_at_K','argmax_at_K','k_before','N_before',
                     'max_gap_before','blue_end_1','blue_start_2','blue_end_2','min_blue_sum'])
    earlier = 0
    for l,K in big.items():
        # Full scan, bypassing dichotomy at both endpoints.
        for k in range(max(l,K-1),K+1):
            f,s,x,y = best(l,k)
            assert f == max(endpoints(l,k,i)[1] for i in range(1,l))-N(l,k)
            assert (f <= 0 and (l < 5 or k>l)) == (k == K)
        if l>100:
            continue
        out = [l,K,*best(l,K)[:2]]
        for k in range(l,K):
            s,x,w,y = witness(l,k)
            earlier += 1
            if k==K-1:
                n = N(l,k)
                out.extend([k,n,best(l,k)[0],s,x,w-1,y])
                if l in (5,6,7,8,9,12,13,18,19,24):
                    word = 'B'*s + 'R'*(x-s-1) + 'B'*(w-x) + 'R'*(n+1-w)
                    assert len(word)==n
                    validate(word,k,range(l,k+1))
                    print('Avoider DP passed',l,k,n,file=sys.stderr)
        writer.writerow(out+['']*(11-len(out)))
    proc = subprocess.run([sys.executable,'-B',str(ROOT/'threshold.py'),*map(str,big)],
                          text=True,capture_output=True,check=True)
    expected = ''.join(f'{l} {k}\n' for l,k in big.items())
    assert proc.stdout == expected
    print('Table and threshold.py match, 3..100 and 3..2048 respectively.',file=sys.stderr)
    print('Avoiding block checks, all earlier k through l=100:',earlier,file=sys.stderr)

if __name__=='__main__':
    main()
