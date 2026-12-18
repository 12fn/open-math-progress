# independent implementation: brute-force machine, canonical run, Lemma 2.2, Thm 2.1, 2.3, grammar W_n, algebra
import sys, itertools
from functools import lru_cache
def bf_sortable(p):
    n=len(p)
    seen=set()
    def rec(i,s1,s2,o):
        key=(i,s1,s2,o)
        if key in seen: return False
        seen.add(key)
        if o==n: return True
        # pops
        for a,b in ((s1,s2),(s2,s1)):
            if a and a[-1]==o+1 and all(a[-1-k]==o+1+k for k in range(len(a))):
                if rec(i,(),b,o+len(a)): return True
        if i<n:
            x=p[i]
            if x==o+1 and rec(i+1,s1,s2,o+1): return True
            for a,b in ((s1,s2),(s2,s1)):
                if (not a) or a[-1]==x+1:
                    if rec(i+1,a+(x,),b,o): return True
        return False
    return rec(0,(),(),0)
def canon(p):
    n=len(p); o=0;A=[];B=[]  # lists as sets
    letters=[];info=[]
    for x in p:
        mode=(1 if A else 0)+(1 if B else 0)
        extra={}
        if x==o+1: o+=1; L='l'
        elif mode==0: B=[x]; L='n'
        elif mode==1:
            if x==min(B)-1: B.append(x); L='b'; extra['bmode']=1
            elif x<min(B)-1: A=[x]; L='d'
            else: A=B; B=[x]; L='u'; extra['g1empty']=(x==max(A)+1)
        else:
            if x==min(A)-1: A.append(x); L='a'
            elif x==min(B)-1: B.append(x); L='b'; extra['bmode']=2; extra['empties']=(x==max(A)+1)
            else: return None
        pops=0
        while True:
            S=A if A else B
            if S and min(S)==o+1:
                o=max(S); pops+=1
                if A: A=[]
                else: B=[]
            else: break
        if pops: L+="'"*pops
        letters.append(L)
        G=None
        mode=(1 if A else 0)+(1 if B else 0)
        if mode==1: G=min(B)-o-1
        info.append(dict(extra,mode=mode,G=G,o=o,A=list(A),B=list(B)))
    return letters,info
def is_simple(p):
    n=len(p)
    for i in range(n):
        lo=hi=p[i]
        for j in range(i+1,n):
            lo=min(lo,p[j]);hi=max(hi,p[j])
            if hi-lo==j-i and j-i+1<n: return False
    return True
def bondpair(l1,i1,l2,i2):
    P=(l1,l2)
    if P in [('l','l'),('l',"l'"),('l',"l''"),('a','a'),('a',"l'"),('a',"l''"),('b','b'),('n','b'),('n',"l'"),('d','a'),('d',"l'"),('u','b')]: return True
    if P==('b',"l'") and i1['bmode']==1: return True
    if P==('n','u') and i2['g1empty']: return True
    if P==('d','b') and i2['empties']: return True
    return False
N=int(sys.argv[1])
for n in range(1,N+1):
    cnt=0;ns=0
    for p in itertools.permutations(range(1,n+1)):
        c=canon(p)
        if n<=8: assert (c is not None)==bf_sortable(p),p
        if c is None: continue
        ns+=1
        L,I=c
        pos1=p.index(1)+1
        for i in range(n-1):
            assert (abs(p[i]-p[i+1])==1)==bondpair(L[i],I[i],L[i+1],I[i+1]),(p,i,L)
        N0=any(I[t-1]['mode']==0 for t in range(1,n))
        N1=any(abs(p[i]-p[i+1])==1 for i in range(n-1))
        N2=any(max(p[:t])-min(p[:t])==t-1 for t in range(2,pos1))
        N3=False;S3=True
        for t in range(1,n):
            if I[t-1]['mode']==1 and I[t-1]['G']>=2:
                g=I[t-1]['G'];o=I[t-1]['o']
                if t+g<=n and set(p[t:t+g])==set(range(o+1,o+g+1)): N3=True
                # S3: u-move before B popped
                top=max(I[t-1]['B']); ok=False
                for s in range(t,n):
                    if L[s]=='u': ok=True;break
                    if top not in I[s]['B'] and top not in I[s]['A']: break
                if not ok: S3=False
        if n>=3:
            assert is_simple(p)==(not(N0 or N1 or N2 or N3)),(p,N0,N1,N2,N3)
            assert N3==(not S3),p
        if is_simple(p): cnt+=1
    print(n,ns,cnt)
