import sys
n=int(sys.argv[1]); M=0
while 5*2**(M+1)<n: M+=1
# 5*2^M < n <= 5*2^(M+1)
a=int(sys.argv[2]) if len(sys.argv)>2 else 1
b=int(sys.argv[3]) if len(sys.argv)>3 else (2*n)//5
s=(a,b,n-a-b)
print('n',n,'M',M,'U',2**M,'start',s)
level={s:''}
for k in range(M+1):
    out=sorted(level.items(), key=lambda t:t[0])
    print('step',k,len(out),' '.join('%s%s'%(str(st).replace(' ',''),'' ) for st,w in out[:60]))
    eq=[st for st in level if len(set(st))<3]
    if eq: print('  EQUAL PAIR at step',k,eq[:5], [level[e] for e in eq[:5]])
    nxt={}
    for st,w in level.items():
        for i in range(3):
            for j in range(3):
                if i!=j and st[i]<=st[j]:
                    t=list(st); t[j]-=t[i]; t[i]*=2; nxt.setdefault(tuple(t), w+'%d%d '%(i,j))
    level=nxt
