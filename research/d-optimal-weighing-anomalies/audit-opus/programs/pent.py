import numpy as np, math
def F_eigs(h):
    # F commutes with Z5 x S_{h/2}: quotient analysis; use dense for h<=128 as check
    ev=[]
    # sum over halves basis: cluster i halves (P_i,Q_i), size h/2; symmetric part 10x10
    M=np.zeros((10,10))
    for i in range(5):
        for s in (1,-1):
            for a in (0,1):
                for b in (0,1): M[2*i+a,2*((i+s)%5)+b]+=h/2
        M[2*i,2*((i+2)%5)+1]+=1; M[2*((i+2)%5)+1,2*i]+=1
    ev+=list(np.linalg.eigvalsh(M))
    ev+=[1]*(5*(h//2-1))+[-1]*(5*(h//2-1))
    return np.array(ev)
def dense(h):
    A=np.zeros((5*h,5*h))
    cl=np.arange(5*h)//h
    A[:]=((cl[:,None]-cl[None,:])%5==1)|((cl[:,None]-cl[None,:])%5==4)
    for i in range(5):
        for x in range(h//2):
            a=i*h+x;b=((i+2)%5)*h+h//2+x;A[a,b]+=1;A[b,a]+=1
    return A
if __name__=='__main__':
    for h in (4,8,16):
        A=dense(h); assert A.max()==1 and (A.sum(0)==2*h+1).all() and np.allclose(np.sort(np.linalg.eigvalsh(A)),np.sort(F_eigs(h)))
        A=A.astype(object).astype(int); A2=A@A; print(h,np.trace(A2@A)==15*h*h,np.trace(A2@A2)<=30*h**4+20*h**3+60*h*h+5*h)
    from mpmath import mp,mpf,log
    mp.dps=60
    def gap(h,t): # lower bound of log c_F(z)/c_D(z), D any bipartite d-regular graph on 5h vertices
        from fractions import Fraction
        d=2*h+1;z=mpf(5*h)/2*t+d
        if not hasattr(gap,'c'):gap.c={}
        # charpoly part: eigenvalues of 10x10, use mp eigs
        if h not in gap.c:
            M=mp.zeros(10)
            for i in range(5):
                for s in (1,-1):
                    for a in (0,1):
                        for b in (0,1): M[2*i+a,2*((i+s)%5)+b]+=mpf(h)/2
                M[2*i,2*((i+2)%5)+1]+=1; M[2*((i+2)%5)+1,2*i]+=1
            gap.c[h]=[x for x in mp.eigsy(M,eigvals_only=True)]
        lf=sum(log(1-x/z) for x in gap.c[h])+5*(h//2-1)*log(1-1/z**2)
        up=log(1-d*d/z**2)+d*d/z**2-mpf(5*h*d)/(2*z*z)
        return lf-up
    for k in range(3,18):
        h=2**k; w=[t for t in range(1,max(3,h//25+3)) if gap(h,t)>0] if k<14 else []
        print(h,'h/32=',h/32,'t with proven strict comparison:',(w[0],w[-1],len(w)) if w else w, 'at h/32:',mp.nstr(gap(h,max(1,h//32)),5))
    for h,t in ((128,3),(256,3),(65536,2048)): print(h,t,mp.nstr(gap(h,t),8), 'z^4 scaled', mp.nstr(gap(h,t)*((mpf(5*h)/2*t+2*h+1)/h)**4,8))
