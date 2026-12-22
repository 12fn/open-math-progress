"""Random test of the three-change block bound in EXTENSION.md: a common, k=(1,1,kf), kf<1, greedy, may leave good."""
import random,math
random.seed(1);bad=0;N=300000;worst=-9
for _ in range(N):
    a=random.random();kf=random.random();k=[1,1,kf]
    p=[random.choice([0,random.random(),1]) for _ in range(3)];cur=random.randrange(3);x=random.randrange(2);tot=0
    for m in range(3):
        t=random.choice([0,random.expovariate(1),random.expovariate(20)])
        p=[a+(q-a)*math.exp(-t/k[i]) for i,q in enumerate(p)]
        if t>0:x=random.randrange(2)
        h=[i for i in range(3) if i!=cur];M=max(p[i] for i in h);j=random.choice([i for i in h if p[i]==M])
        tot+=k[j]*min(p[j],a)-k[cur]*min(x,a);p[cur]=x;x=int(random.random()<p[j]);cur=j
    e=tot-a*(2+kf);worst=max(worst,e);bad+=e>1e-12
print("blocks",N,"violations",bad,"largest (sum - bound)",worst)
