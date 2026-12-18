import sys
from collections import Counter
n=int(sys.argv[1]); a=int(sys.argv[2]); P=int(sys.argv[3]); M=0
while 5*2**(M+1)<n: M+=1
U=2**M
s=(a,P,n-a-P); ninv=pow(n,-1,a)
level={s}
for k in range(M+1):
    pat=Counter()
    for st in level:
        r=tuple(sorted(((v*ninv)%a) for v in st))
        pat[r]+=1
    mn=min(min(st) for st in level)
    eq=sum(1 for st in level if len(set(st))<3)
    # how many states still have an entry that is a*2^j
    tracked=sum(1 for st in level if any(v%a==0 for v in st))
    print('step',k,'states',len(level),'equal',eq,'with entry =0 mod a:',tracked,'min entry/U %.3f'%(mn/U),'patterns:',len(pat),pat.most_common(4))
    nxt=set()
    for st in level:
        for i in range(3):
            for j in range(3):
                if i!=j and st[i]<=st[j]:
                    t=list(st); t[j]-=t[i]; t[i]*=2; nxt.add(tuple(sorted(t)))
    level=nxt
