"""Exact maxima for words of length at most 10, straight from the definitions, without any theory.

'max independent' is M_I(n) and 'max single' is M_S(n). The proofs do not use these numbers.
The last lines repeat the check of two prefixes for Theorem 2."""
from itertools import product

def legal(w, equality):
    for left in range(len(w)):
        for right in range(left+1,len(w)+1):
            part=w[left:right]
            for period in range(1,len(part)+1):
                if part[period:]==part[:-period]:
                    diff=3*len(part)-7*period
                    if diff>0 or (diff==0 and not equality):
                        return False
                    break
    return True

def counts(w,equality):
    choices=[]
    for i in range(1,len(w)):
        bits=[a for a in "01" if legal(w[:i]+a+w[i:],equality)]
        if bits:
            choices.append((i,bits))
    # Visit gaps in descending order so earlier indices are unchanged.
    def visit(k,variants):
        if not k:
            return 0
        i,bits=choices[k-1]
        best=visit(k-1,variants)
        for a in bits:
            extra=[v[:i]+a+v[i:] for v in variants]
            if all(legal(v,equality) for v in extra):
                best=max(best,1+visit(k-1,variants+extra))
        return best
    return visit(len(choices),[w]),len(choices)

for equality in (False,True):
    print('equality allowed',equality,'columns n, words, max independent, max single')
    for n in range(11):
        data=[counts(w,equality) for u in product('01',repeat=n)
              if legal(w:=''.join(u),equality)]
        I,S=map(max,zip(*data))
        print(n,len(data),I,S)
        if equality and (10*I<n-1 or 59*S<16*(n-1)):
            raise RuntimeError(n)

# The two prefixes in the proof of Theorem 2: 24 letters of 001T and 32 letters of 0010T, T the Thue-Morse word.
T = '0'
while len(T) < 32:
    T += T.translate(str.maketrans('01', '10'))
if not (legal(('001' + T)[:24], False) and legal(('0010' + T)[:32], False)):
    raise RuntimeError('prefixes')
print('the prefixes of 001T and 0010T are strictly legal')
