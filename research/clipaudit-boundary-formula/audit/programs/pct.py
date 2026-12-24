# percentages: beta(n,alpha) with own risk program, bisection on 1e-6 grid
import subprocess,math
from scipy.stats import norm
from concurrent.futures import ThreadPoolExecutor
def risk(n,p,strict=1):
    o=subprocess.run(['./myfp3','risk',str(p),'1000000',str(strict),str(n)],capture_output=True,text=True).stdout.split('\n')[1]
    return float(o.split('risk=')[1].split()[0])
def beta(x):
    n,a=x; lo,hi=500000,min(8*10**6,int(1e6*math.sqrt((n+1)//2))+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if risk(n,m)<=a*(1+1e-10): hi=m
        else: lo=m
    return hi/1e6
ns=[100,300,1000,3000,10000,30000,100000,300000,1000000]+[101,151,301,1001,3001,10001,30001,100001]
al=[.5,.3,.2,.1,.05,.02,.01]
J=[(n,a) for n in ns for a in al]+[(100,1e-10),(100,.4088),(100,.4089),(101,1e-10)]
with ThreadPoolExecutor(4) as P: B=dict(zip(J,P.map(beta,J)))
F=lambda n,z:1+.075*math.log(n)+.7*z
G=lambda n,z:.25+.7*math.log(math.log(n))+.55*z+.05*z*z
for n in ns[:9]: print(n,*['%.4f'%B[n,a] for a in al])
for nm,f in(('G',G),('F',F)):
    e=[(f(n,norm.isf(a))/B[n,a]-1,n,a) for n in ns for a in al]; u=[x for x in e if x[2]<=.2]; ev=[x for x in e if x[1]%2==0]
    print(nm,'mean',sum(x[0] for x in e)/len(e),'max',max(e),'a<=.2',max(u),'min',min(e),'even mean',sum(x[0] for x in ev)/len(ev))
    print(nm,[(k,B[k],f(k[0],norm.isf(k[1]))/B[k]-1) for k in J[-4:]])
