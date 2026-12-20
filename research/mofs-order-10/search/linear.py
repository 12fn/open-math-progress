from quot import *
def reduce(L):
 piv=[]; j=0
 for i in range(len(L[0])):
    if (t:=next((k for k in range(j,len(L)) if L[k][i]%5),None)) is None:continue
    L[t],L[j]=L[j],L[t]
    u=pow(L[j][i],-1,5)
    L[j]=[(v*u)%5 for v in L[j]]
    for k in range(len(L)):
        if k==j or not L[k][i]:continue
        L[k]=[(v-L[k][i]*b)%5 for v,b in zip(L[k],L[j])]
    piv.append(i);j+=1
 return piv
L=[project(l) for l in open(sys.argv[1]).read().splitlines()]
for i in [0,10,20]:
    L.append([int(j in range(i,i+10) or i==20 and j%10<5)for j in range(20)])
for v in kernel(L):
 E=[[1-2*int(c) for c in l]+[0] for l in open(sys.argv[1]).read().splitlines()]+[[int(i//10==r) for i in range(100)]+[0]for r in range(10)]+[[int(i%10==r) for i in range(100)]+[0]for r in range(10)]
 for j in range(20):
    E.append([int(10*(i//50)+5*((i%10)//5)+(i%10-i//10)%5==j)for i in range(100)]+[v[j]])
 p=reduce(E)
 print(len(p),100 in p)
