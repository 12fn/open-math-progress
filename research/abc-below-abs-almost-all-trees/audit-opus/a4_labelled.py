from mpmath import *
mp.dps=30
f=lambda i,j: sqrt(mpf(i+j-2)/(i*j))-sqrt(mpf(i+j-2)/(i+j))
# LA closed double series: (one end 2+Poi(1), other 1+Poi(1))
print('LA series',sum(f(i,j)*exp(-2)/(factorial(i-2)*factorial(j-1)) for i in range(2,32) for j in range(1,32)))
# finite n exact, contraction count: trees on [n] containing uv with deg u=i, deg v=j
def mean(n):
    s=mpf(0); lgn=(n-2)*log(n)
    for i in range(1,45):
        for j in range(1,45):
            k=i+j-2
            if k<1 or k>n-2: continue
            c=log(binomial(n,2))+log(binomial(n-3,k-1))+(n-2-k)*log(n-2)+log(binomial(k,i-1))-lgn
            s+=f(i,j)*exp(c)
    return s
a=[mean(n)/n for n in (10**4,2*10**4,4*10**4,8*10**4)]
b=[2*y-x for x,y in zip(a,a[1:])]; c=[(4*y-x)/3 for x,y in zip(b,b[1:])]; print('LA from exact finite n',(8*c[1]-c[0])/7)
# brute sanity n=5: labelled trees path 60, star 5, spider 60
p=2*f(1,2)+2*f(2,2); st=4*f(1,4); sp=2*f(1,3)+f(2,3)+f(1,2); print('n=5',mean(5),(60*p+5*st+60*sp)/125)
# L4
t=findroot(lambda t: t*(1+t+t*t/2)-(1+t+t*t/2+t**3/6),1.08); x=1/(1+t+t*t/2)
R=[0]+[x*t**(i-1)/factorial(i-1) for i in range(1,5)]
print('L4',x,t,sum(f(i,j)*R[i-1]*R[j] for i in range(2,5) for j in range(1,5))/t)
