"""Unrestricted lower bound from sampled representatives, exact integers only."""
from math import comb
from sys import argv
from fractions import Fraction as Q

def coefficient(m,r,z):
    # r>=z+2. Denominator before multiplying by petal multiplicity j.
    s = r-z
    denom = s*comb(m,r)
    ans = Q(0)
    for j in range(1,m+1):
        zero = comb(m-j,r)
        one = j*comb(m-j,r-1)
        # Number of r-sets selecting one petal at this point AND its core.
        joint = j*comb(m-j-1,r-2) if j<m else 0
        val = denom-s*zero-(s-1)*(one-joint)
        ans = max(ans,Q(val,j*denom))
        if ans*(j+1)>=1:break
    return ans

def table(n):
    coef=[{} for i in range(n+1)]
    for m in range(2,n+1):
        for z in range(m-1):
            coef[m][z]=min(coefficient(m,r,z) for r in range(z+2,m+1))
    return coef

def lower(t,coef,prior):
    # prior[j] lower bound for B_j from smaller instances, j<t
    def possible(W):
        U=[W*i//t for i in range(t+1)]
        while True:
            count=[t]*t
            for m in range(2,t+1):
                for z,c in coef[m].items():
                    count[z]=min(count[z],U[m]*c.numerator//c.denominator)
            # count[z] is an upper bound on the number of parts of cost <= z.
            for z in reversed(range(t-1)):
                count[z]=min(count[z],count[z+1])
            costs=[]
            z=0
            for i in range(1,t+1):
                while count[z]<i:z+=1
                costs.append(z)
            L=[0]
            for j,x in enumerate(costs,1):
                L.append(max(L[-1]+x,prior[j] if j<t else 0))
            if any(a>b for a,b in zip(L,U)):return False
            changed=False
            for j in range(t-1,0,-1):
                v=min(U[j+1]-costs[j],U[j+1]*j//(j+1))
                # B_j bounded by B_{j-1} and by suffix costs forced by d_j.
                v=min(v,(W+(t-j)*U[j-1])//(t-j+1))
                if v<U[j]:U[j]=v;changed=True
            if not changed:return True
    lo,hi=prior[-1],t*(t-1)//2
    while lo<hi:
        m=(lo+hi)//2
        if possible(m):hi=m
        else:lo=m+1
    return lo

def main(n):
    bounds=[0,0,1,3,6,10,14]
    coef=table(n)
    for t in range(7,n+1):
        b=lower(t,coef,bounds)
        bounds.append(b)
        if t in [6,10,20,30,36,40,50,60,80,100,n]:
            print(t,"b >=",b,"savings <=",t*(t-1)//2-b,flush=True)
if __name__=="__main__":
    main(int(argv[1]) if len(argv)>1 else 40)
