"""Proof checker II. KS time, from collision. Interval Taylor/Lagrange.
Independent of the half-angle method, probe and external libraries."""
import math
import sys
from itertools import permutations

def test(cond,why):
    if not cond:
        raise ArithmeticError(why)

# Dyadic interval primitives. No floating point operations.
P=166
D=1<<P
def interval(a,b=None,den=1):
    if b is None:
        b=a
    return (a*D//den,-((-b)*D//den))
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def minus(x):
    return (-x[1],-x[0])
def sub(x,y):
    return (x[0]-y[1],x[1]-y[0])
def scale(k,x):
    a,b=x
    return (k*a,k*b) if k>=0 else (k*b,k*a)
def times(x,y):
    a,b=x
    c,d=y
    ac,ad,bc,bd=a*c,a*d,b*c,b*d
    return (min(ac,ad,bc,bd)>>P,-((-max(ac,ad,bc,bd))>>P))
def reciprocal(x):
    a,b=x
    test(a*b>0,"division by interval containing 0")
    return ((D*D)//b,-((-D*D)//a))
def divide(x,y):
    return times(x,reciprocal(y))
def square(x):
    return times(x,x)
def sqrt(x):
    test(x[0]>0,"sqrt")
    return (math.isqrt(x[0]*D),math.isqrt(x[1]*D)+1)
def contains(outer,x):
    return outer[0]<x[0] and x[1]<outer[1]
def check_range(x,a,b,d,reason):
    test(x[0]*d>a*D and x[1]*d<b*D,reason+" "+str(x))
def total(xs):
    lo=hi=0
    for l,r in xs:
        lo+=l
        hi+=r
    return lo,hi
def conv(u,v,n):
    return total(times(u[k],v[n-k]) for k in range(n+1))

zero,unit=interval(0),interval(1)
# State order: A, V, rows of ascending transfer G in order
# Re B, Re W, Im B, Im W. Entries within each row use the same
# order for columns. The second 18 entries are partials w.r.t. Gamma.
def coefficients(state,g,degree):
    a,v,*rows=[[x] for x in state[:18]]
    da,dv,*drows=[[x] for x in state[18:]]
    z,w,dz,dw=[],[],[],[]
    for n in range(degree):
        z.append(conv(a,a,n))
        dz.append(scale(2,conv(a,da,n)))
        w.append(conv(z,z,n))
        dw.append(scale(2,conv(z,dz,n)))
        def push(f,t):
            f.append((t[0]//(n+1),-((-t[1])//(n+1))))
        push(v,minus(add(times(g,a[n]),scale(3,conv(w,a,n)))))
        push(dv,minus(total([a[n],times(g,da[n]),scale(3,add(conv(dw,a,n),conv(w,da,n)))])))
        push(a,v[n])
        push(da,dv[n])
        for i in range(16):
            # i^8 is same component in other real plane
            k=2 if i<8 else -2
            j=i^8
            value=scale(k,conv(z,rows[j],n))
            deriv=scale(k,add(conv(dz,rows[j],n),conv(z,drows[j],n)))
            if i&4:
                j=i-4
                l=9 if i<8 else -3
                value=add(value,sub(scale(l,conv(w,rows[j],n)),times(g,rows[j][n])))
                deriv=total([deriv,scale(l,add(conv(dw,rows[j],n),conv(w,drows[j],n))),
                             minus(rows[j][n]),minus(times(g,drows[j][n]))])
            else:
                value=add(value,rows[i+4][n])
                deriv=add(deriv,drows[i+4][n])
            push(rows[i],value)
            push(drows[i],deriv)
    return [a,v,*rows,da,dv,*drows]

step=interval(1,den=64)
span=(0,step[1])
degree=19
def validated_poly(state,g):
    # Bound the entire extended state on the step by strict Picard inclusion.
    widths=[3,7]+[12]*16+[5,9]+[16]*16
    for attempt in range(12):
        tube=[add(y,times(interval(-k,k),step)) for y,k in zip(state,widths)]
        rates=coefficients(tube,g,1)
        bad=[not contains(b,add(y,times(span,f[1]))) for b,y,f in zip(tube,state,rates)]
        if not any(bad):
            break
        widths=[k*2 if grow else k for k,grow in zip(widths,bad)]
    else:
        raise ArithmeticError("no tube")
    poly=coefficients(state,g,degree-1)
    for p,r in zip(poly,coefficients(tube,g,degree)):
        p.append(r[-1])
    return poly

def horner(p,t):
    s=p[-1]
    for c in p[-2::-1]:
        s=add(c,times(t,s))
    return s

def apex(g):
    state=[zero,sqrt(interval(2))]+[unit if i%5==0 else zero for i in range(16)]+[zero]*18
    for i in range(51):
        p=validated_poly(state,g)
        out=[horner(f,step) for f in p]
        if out[1][1]<0:
            test(state[1][0]>0 and 40<=i<=49,"turning interval")
            break
        state=out
    else:
        raise ArithmeticError("no turn")
    # Contract the time event by interval Newton with automatic inclusion.
    s=span
    for _ in range(8):
        m=sum(s)//2
        a=horner(p[0],s)
        acc=minus(times(a,add(g,scale(3,square(square(a))))))
        test(acc[1]<0,"acceleration sign")
        new=sub((m,m),divide(horner(p[1],(m,m)),acc))
        s=max(s[0],new[0]),min(s[1],new[1])
        test(s[0]<=s[1],"turning time")
    state=[horner(f,s) for f in p]
    rate=coefficients(state,g,1)
    dt=minus(divide(state[19],rate[1][1]))
    perm=[0,2,1,3]
    def matrix(offset):
        return [[state[offset+4*i+j] for j in perm] for i in perm]
    G=matrix(2)
    dg=[[add(state[20+4*i+j],times(dt,rate[2+4*i+j][1])) for j in perm] for i in perm]
    return G,dg

# Matrix operations in (Re B, Im B, Re W, Im W)
def product(a,b):
    return [[total(times(x,y) for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def plus(a,b):
    return [[add(x,y) for x,y in zip(r,s)] for r,s in zip(a,b)]
def negative(a):
    return [[minus(x) for x in row] for row in a]
def det3(a):
    terms=[]
    for p in permutations(range(3)):
        inv=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        terms.append(scale((-1)**inv,times(a[0][p[0]],times(a[1][p[1]],a[2][p[2]]))))
    return total(terms)
def inverse(a):
    # adjugate, using only det(G) = 1 (trace of generator is zero)
    return [[scale((-1)**(i+j),det3([[a[u][v] for v in range(4) if v!=i]
               for u in range(4) if u!=j])) for j in range(4)] for i in range(4)]
def reverse(a):
    return [[scale(1 if (i in (0,3))==(j in (0,3)) else -1,x)
             for j,x in enumerate(row)] for i,row in enumerate(a)]
def matrix_data(h):
    g=sub(divide(interval(2),h),square(h))
    check_range(g,45211682274,45211682275,10**10,"Jacobi")
    gprime=minus(add(divide(interval(2),square(h)),scale(2,h)))
    G,dg=apex(g)
    H=inverse(G)
    F=reverse(H)
    df=negative(reverse(product(product(H,dg),H)))
    M=negative(product(G,F))
    dm=negative(plus(product(dg,F),product(G,df)))
    L=negative(product(F,G))
    return F,[[times(gprime,x) for x in r] for r in df],M,dm,L

def trace(A):
    return add(A[0][0],A[3][3])
def cross(A,B):
    return sub(times(A[0][0],B[3][3]),times(A[0][3],B[3][0]))
def polynomial(A,x):
    return add(times(x,sub(x,trace(A))),cross(A,A))
def main(path):
    with open(path) as f:
        items=[int(word) for word in f.read().split()]
    test(len(items)==34,"certificate length")
    a,b=items[:2]
    test(4253432181040<a<b<4253432181046,"height")
    den=10**13
    h=interval(a,b,den)
    F,Dh,M,dM,L=matrix_data(h)
    for n,(x,m) in enumerate(zip((x for A in (F,Dh) for r in A for x in r),items[2:])):
        check_range(x,m-1,m+1,10**5,"table entry "+str(n))
    # Bracket both simple roots of the 2x2 characteristic polynomial.
    for l,r,sgn in [(70710,70711,1),(90736,90738,-1)]:
        for i,k in [(l,sgn),(r,-sgn)]:
            test(scale(k,polynomial(M,interval(i,den=100000)))[0]>0,"index location")
    s=interval(70710,70711,100000)
    ds=divide(sub(times(s,trace(dM)),add(cross(dM,M),cross(M,dM))),
              sub(scale(2,s),trace(M)))
    check_range(ds,1994,1996,10000,"slope")
    # At the root, use s = sqrt(1/2).
    c=sqrt(interval(1,den=2))
    for A,i,j,low in [(M,0,3,223),(M,1,2,-329),(L,0,3,131),(L,1,2,-196)]:
        test(scale(-1 if i==0 else 1,A[i][j])[0]>0,"off diagonal")
        check_range(divide(sub(c,A[i][i]),A[i][j]),low,low+1,100,"direction")
    # Check the sign change directly at the two endpoints. c is below
    # the second root, so positive means the smaller index exceeds c.
    for endpoint,sgn in [(a,1),(b,-1)]:
        A=matrix_data(interval(endpoint,den=den))[2]
        y=polynomial(A,c)
        print("at",endpoint,"polynomial * 2^166 in",y)
        test(scale(sgn,y)[0]>0,"endpoint sign")
    print("PASS (ascending, KS time)")
if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else "certificate.txt")
