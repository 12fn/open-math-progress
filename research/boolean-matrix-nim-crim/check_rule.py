#!/usr/bin/env python3
"""Exhaustive check of the P-position rule for the word game (stdlib only).

Word game: positions are words over {r,c} that are empty or start with r and end with c.
Move: delete one letter, then strip leading c's and trailing r's.  Last mover wins.

Rule: write w by run lengths (a_1,...,a_2k).  p = max number of leading pairs (a_{2i-1},a_{2i}) = (1, odd),
q = max number of trailing pairs (odd, 1).  w is a P-position  iff  |w| is even and min(p+q, k) is even.

Usage: check_rule.py L      (all stripped words of length <= L, brute-force win/lose by memoised search)
"""
import sys
def strip(w):
    i=0
    while i<len(w) and w[i]=='c': i+=1
    j=len(w)
    while j>i and w[j-1]=='r': j-=1
    return w[i:j]
def runs(w):
    out=[];p=None
    for ch in w:
        if ch==p: out[-1]+=1
        else: out.append(1); p=ch
    return out
def rule(w):
    if len(w)%2: return False
    a=runs(w); k=len(a)//2
    p=0
    while p<k and a[2*p]==1 and a[2*p+1]%2==1: p+=1
    q=0
    while q<k and a[2*k-1-2*q]==1 and a[2*k-2-2*q]%2==1: q+=1
    return min(p+q,k)%2==0
def main(L):
    isP={"":True}
    bad=0; tot=0
    for l in range(1,L+1):
        cntP=0
        n=max(l-2,0)
        for x in range(1<<n) if l>=2 else []:
            w='r'+''.join('c' if x>>i&1 else 'r' for i in range(n))+'c'
            p=True
            for i in range(l):
                if i>0 and w[i]==w[i-1]: continue
                if isP[strip(w[:i]+w[i+1:])]: p=False; break
            isP[w]=p; tot+=1; cntP+=p
            if p!=rule(w):
                bad+=1
                if bad<10: print("MISMATCH",w,runs(w),p)
        print("length",l,"words",(1<<n) if l>=2 else 0,"P",cntP,flush=True)
    print("total words",tot,"mismatches",bad)
    for n in range(1,L//2+1): assert isP["rc"*n]==(n%2==0)
    print("U_n=(rc)^n is P iff n even: checked for n <=",L//2)
if __name__=="__main__": main(int(sys.argv[1]))
