"""Theorem 1: build the words w_k and check every step of the proof.
   python3 construct.py          all checks for k = 1 to 6
   python3 construct.py word K   print w_K
"""
import sys
from itertools import accumulate

def parts(k):
    """x_k and w_k, by the recursion in the text."""
    x = ''
    for i in range(k):
        r = (3**i+1)//2
        s, t = '0'*r + '1', '0'*r + '1'*(1+3**i)
        x = x + s + x + t + x + s + x
    twice = ''.join(c+c for c in x)
    return x, twice + x + '0'*x.count('0') + '1'*x.count('1') + twice

def length(k):
    return 24*4**k - 15*3**k - 9

def check(k):
    x, w = parts(k)
    A = [2*4**i - 3**i for i in range(k+1)]
    T = (x.count('0'), x.count('1'))
    assert T == (A[k] - (3**k+1)//2, A[k]-1) and len(w) == length(k) == 6*sum(T)
    # p(c) for 0 <= c < 4^k: binary digit 2i has weight u_i, binary digit 2i+1 has weight v_i
    p = [(0, 0)]
    for i in range(k):
        for u in ((A[i], A[i]), (2*A[i], 2*A[i]+3**i)): p += [(a+u[0], b+u[1]) for a, b in p]
        assert 2*sum(A[:i]) < A[i] and 2*sum(3**j for j in range(i)) == 3**i - 1
    ones = [0, *accumulate(map(int, x))]
    assert all(ones[a+b] == b for a, b in p) and p[-1] == T      # the path of x_k passes through every p(c)
    ones = [0, *accumulate(map(int, w))]
    n = len(w); size = [a+b for a, b in p]; t = size[-1]
    found = set(); rows = []
    for a in range(4**k):
        free = 4**k - 1 - a; b = free
        while True:                                              # all b without a common binary digit 1
            start, mid, end = 2*size[a], 2*t + size[a+b], 4*t + 2*size[b]
            assert 0 <= start < mid < end <= n and mid-start == end-mid
            assert ones[mid]-ones[start] == ones[end]-ones[mid]
            assert ones[start] == 2*p[a][1] and ones[mid] == 2*T[1] + p[a+b][1] and ones[end] == 4*T[1] + 2*p[b][1]
            found.add((end-start, ones[end]-ones[start])); rows.append((a, b, start, mid, end))
            if not b: break
            b = (b-1) & free
    assert len(rows) == len(found) == 9**k
    runs = 1 + sum(c != d for c, d in zip(w, w[1:]))
    assert runs == 6*4**k - 4 and n*runs >= 2*9**k               # at most n*runs/2 types are possible
    return w, rows, runs

if __name__ == '__main__':
    if len(sys.argv) > 1:
        sys.stdout.write(parts(int(sys.argv[2]))[1])
    else:
        for k in range(1, 7):
            w, rows, runs = check(k)
            print(f'k={k}: length {len(w)}, {len(rows)} chosen squares, all of different type, {runs} runs')
            if k == 1:
                print(w)
                for a, b, s, m, e in sorted(rows):
                    h = w[s:m]
                    print(f'  a={a:02b} b={b:02b}  cuts {s:2} {m:2} {e:2}  half has {h.count("0"):2} zeros {h.count("1"):2} ones  {h}|{w[m:e]}')
