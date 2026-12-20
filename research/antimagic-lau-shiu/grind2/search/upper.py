from choice import check,F
def best(b,a,mode):
 m=4*b-1
 opts=[]
 for (b,m,A,L,f,x,d,t),n,k in check(b,m,a):
    if n<2*b:continue
    # signed micro corrections to the types
    V=[]
    for lo in range(-b,b+1):
        for hi in range(-b*2,b*2+1):
            C=F(f*hi+(a-f)*lo,a)
            j=F(C*(m-b),b)
            if j.denominator>1 or (j+n*(1-mode))%2!=1:continue
            v=b-j-hi-lo
            pp=max(abs(-F(m+b,2)*c-F(b,2)*j) for c in (lo,hi))
            if pp>b*(n-1)/2:continue
            if (x+d)*n*(1+mode)+hi<=x*n*(1+mode)+lo:continue
            V.append((float((abs(v)+.03*max(abs(lo),abs(hi))+.05*pp/b)/n),lo,hi,v,pp))
    if V:
        score,lo,hi,v,pp=min(V)
        opts.append((score-0.5*k,(b,m,a,L,f,x,d,t,lo,hi,mode),k,n,v,pp))
 return sorted(opts)
if __name__=='__main__':
 import sys
 for b,a in [tuple(map(int,s.split(','))) for s in sys.argv[1:]]:
    for mode in range(2):
        V=best(b,a,mode)
        for score,param,k,n,v,pp in V[:1]: print(*param,flush=True)
