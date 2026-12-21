# Independent check of the upper-bound caps, covering, pointwise linear bounds, and
# the resulting load inequalities (exact rationals). Written by the auditor.
from fractions import Fraction as F
I=lambda t,k: 1 if k>=t else 0
D=lambda t,k: max(k-t,0)
caps={4:[lambda k:I(1,k)+5*D(1,k)//34,
         lambda k:I(2,k)+I(7,k)+I(11,k)+7*D(11,k)//34,
         lambda k:49*k//136,
         lambda k:I(4,k)+I(5,k)+5*D(5,k)//17],
      5:[lambda k:I(1,k)+I(10,k)+I(19,k)+I(27,k)+D(27,k)//10,
         lambda k:I(2,k)+23*D(2,k)//150,
         lambda k:I(3,k)+23*D(3,k)//100,
         lambda k:73*k//250,
         lambda k:I(5,k)+I(6,k)+23*D(6,k)//100]}
# pointwise linear majorants: (scale, coefV, {t:coef})
lin={4:[(34,5,{1:29}),(34,7,{2:20,7:-1,11:6}),(136,49,{}),(17,5,{4:-3,5:12})],
     5:[(10,1,{1:9,10:1,19:1,27:2}),(150,23,{2:104}),(100,23,{3:31}),(250,73,{}),(100,23,{5:-15,6:77})]}
K=200000 if __name__=="__main__" else 10
for m in (4,5):
    for k in range(0,K):
        s=sum(c(k) for c in caps[m]); assert s>=k,(m,k)
        for i,c in enumerate(caps[m]):
            assert c(k+1)>=c(k)
            sc,cv,d=lin[m][i]
            assert sc*c(k)<=cv*k+sum(v*I(t,k) for t,v in d.items()),(m,i,k)
    assert all(c(0)==0 for c in caps[m])
    # asymptotic: sum a_i/D >= 1 gives coverage beyond; check slack growth
    print(m,"caps cover and majorants hold for k<",K)
# Simulate the greedy rule and get the word
def word(m,n):
    C=[0]*m; w=[]
    for k in range(1,n+1):
        for i in range(m):
            if C[i]<caps[m][i](k): C[i]+=1; w.append(i); break
        else: raise Exception
    return w
# Asymptotic coverage proof: sum floor >= sum (exact arg) - m*(D-1)/D, exact args linear with slope sum>1
for m,(Dd,a,b,k0) in {4:(136,(20,28,49,40),(116,100,0,72),11),5:(1500,(150,230,345,438,345),(1950,1040,465,0,930),27)}.items():
    for k in range(k0,k0+5000):
        for i,c in enumerate(caps[m]): assert c(k)==(a[i]*k+b[i])//Dd,(m,i,k)
    assert sum(a)>Dd
    # floor sum >= (sum a k + sum b - m(Dd-1))/Dd >= k  iff k >= (m(Dd-1)-sum b)/(sum a - Dd)
    thr=F(m*(Dd-1)-sum(b),sum(a)-Dd); print(m,"linear tail covers for k >=",thr, "(checked numerically to",K,")")
if __name__=="__main__": import json; json.dump({m:word(m,400) for m in (4,5)},open('words.json','w'))
print("words written")
