# Independent recomputation of the claimed threshold from the lower-bound colourings,
# plus direct verification (independent DP checker) that those colourings avoid solutions.
import sys
from math import comb
from schur_search import P, check_colouring
def Ys(l,k,s):
    j=l-s; C=comb(l,2); m=k-l; A=k+C; X=A+k*s
    return j*X+comb(s+1,2)+m+comb(j,2), X
def K_formula(l):
    m=0
    while True:
        k=l+m
        ok = (m>=1 or l<=4) and all(Ys(l,k,s)[0]<=P(l,k) for s in range(1,l))
        if ok: return k
        m+=1
def claimed_K(l):
    # README.md boxed formula
    from math import isqrt
    C=comb(l,2); best=1 if l>=5 else 0
    for s in range(1,l):
        a=l+C-s*(l-1-s); b=s*comb(l-1,2)-(l-1)*s*s-C
        D=a*a+4*max(0,b); r=isqrt(D); 
        if r*r<D: r+=1  # ceil sqrt; then ceil((r-a)/2) need care
        # exact: least m>=0 with m(a+m)>=b
        mm=0
        while mm*(a+mm)<b: mm+=1
        best=max(best,mm)
    return l+best
def colour_Ys(l,k,s):
    n=P(l,k); Y,X=Ys(l,k,s)
    return [0]+[2 if (x<=s or x>=X) else 1 for x in range(1,n+1)]
def colour_diag(l):
    k=l; n=P(l,k); Y,X=Ys(l,k,1)
    return [0]+[2 if (x<=1 or X<=x<Y) else 1 for x in range(1,n+1)]
if __name__=='__main__':
    L=int(sys.argv[1]); check=int(sys.argv[2])
    for l in range(3,L+1):
        K=K_formula(l); K2=claimed_K(l)
        line=f"l={l} K_mine={K} K_claimed={K2} {'OK' if K==K2 else 'DIFF'}"
        if check and l<=check:
            # verify failure colourings for all l<=k<K
            res=[]
            for k in range(l,K):
                if k==l and l>=5 and all(Ys(l,k,s)[0]<=P(l,k) for s in range(1,l)):
                    col=colour_diag(l); tag='diag'
                else:
                    s=max(range(1,l),key=lambda s:Ys(l,k,s)[0]-P(l,k)); col=colour_Ys(l,k,s); tag=f's={s}'
                res.append((k,tag,check_colouring(l,k,col,'exact') and check_colouring(l,k,col,'atleast')))
            line+=' '+str(res)
        print(line,flush=True)
