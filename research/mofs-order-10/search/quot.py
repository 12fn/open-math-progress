from fractions import Fraction as F
import sys
def project(line):
 z = [0]*20
 for k,c in enumerate(line):
    i,j=divmod(k,10)
    z[10*(i//5)+5*(j//5)+(j-i)%5]+=1-2*int(c)
 return z
def rref(L):
 j=0;piv=[]
 for i in range(20):
    if (t:=next((k for k in range(j,len(L)) if L[k][i]),None)) is None:continue
    L[t],L[j]=L[j],L[t]
    u=L[j][i]
    L[j]=[F(v,u) for v in L[j]]
    for k in range(len(L)):
        if k==j or not L[k][i]:continue
        L[k]=[v-L[k][i]*b for v,b in zip(L[k],L[j])]
    piv.append(i);j+=1
 return piv,L[:j]
def kernel(L):
 from itertools import product
 piv,L=rref(L)
 non=[i for i in range(20) if i not in piv]
 for vs in product(range(-5,6,2),repeat=len(non)):
    z=[0]*20
    for i,q in zip(non,vs):z[i]=q
    for i,row in zip(piv,L):
        a=-sum(row[j]*q for q,j in zip(vs,non))
        if a.denominator>1 or a%2!=1 or abs(a)>5:break
        z[i]=int(a)
    else:
        if sum(i*a for i,a in enumerate(z))%5==0 and z[0]>0:yield z
if __name__=='__main__':
 L=[project(l) for l in open(sys.argv[1]).read().splitlines()]
 for i in [0,10,20]:
    L.append([int(j in range(i,i+10) or i==20 and j%10<5)for j in range(20)])
 for v in kernel(L):print(v,sum(a*a for a in v))
