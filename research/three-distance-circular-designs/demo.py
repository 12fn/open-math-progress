"""Direct verification of sample expansions without using any of the proof tests."""
import sys
from expand import make

def verify(n,word,full):
    L=n*n if full else n*(n-1)
    if len(word)!=L or max(word)>=n:
        raise ValueError("format")
    for d in (1,2,3):
        seen=bytearray(n*n)
        for j,x in enumerate(word):
            y=word[(j+d)%L]
            if seen[x*n+y] or (not full and x==y):
                raise ValueError((n,d,j,x,y))
            seen[x*n+y]=1

if __name__=="__main__":
    for arg in sys.argv[1:]:
        n=int(arg)
        s,o=make(n)
        verify(n,s,True)
        verify(n,o,False)
        if s[:15]!=o[:15]:raise ValueError("match")
        o[0]=o[1]
        try:verify(n,o,False)
        except ValueError:pass
        else:raise RuntimeError("accepted mutation")
        print(n,"both circles and alignment verified, mutation rejected",flush=True)
