from own import *
def sysm(n,A,L,h,s):
    a=lambda x:Du(F(L))+Du(F(A))/(Du(1)+x**h); I=lambda x:x
    return dict(n=n,a=[a]*n,dr=[I]*n,k=[I]*n,dp=[I]*n),[F(s)]*(2*n)
def go(tag,*q):
    S,X=sysm(*q); P=charp(jac(S,X)); D=hdets(P); ind,g=rhp(P); r=(ind+2*q[0])//2
    print(tag,"sign",''.join('+' if d>0 else '-' if d<0 else '0' for d in D),"unstable",r,"on axis",g,flush=True); return D,r
if __name__=="__main__":
  D,r=go("n5 h6",5,2,0,6,1); assert [int(d) for d in D]==[10,330,21120,1812096,154632192,14454485760,-3566730365440,-523269821209520,30502945385685152,7442718674107177088]
if __name__=="__main__": go("n5 h3",5,260,0,3,4); go("n7 h2, a=30/(1+p^2), s=3",7,30,0,2,3)
for n in (range(5,22,2) if __name__=="__main__" else ()):
    al=F(4*n*n+49,3*n*n); de=F(2*n*n-49,4*n*n+49); D,r=go("fam %d"%n,n,al*(1-de),al*de,6,1); assert D[-2]>0 and r==4
