# Zixuan He's four maximum-insertion updates (from the DataCite description), against the block recurrence.
import pickle
from collections import Counter
a=pickle.load(open('a.pkl','rb')); st=Counter({'':1}); N=60
for n in range(N+1):
    assert sum(st.values())==a[n],n
    if n: assert len(st)==n*n,(n,len(st))
    nx=Counter()
    for w,c in st.items():
        nx['E'+w]+=c
        r=len(w)-len(w.lstrip('E'))
        for h in range(1,r+1): nx['O'+'E'*h]+=c
        for i in range(1,len(w)+1):
            t=0
            while i+t<len(w) and w[i+t]=='E': t+=1
            nx[w[:i]]+=c*(1+t)
        for i,x in enumerate(w):
            if x=='E': nx[w[:i]+'O']+=c
    st=nx
print('He rule = block recurrence for n<=',N,'; n^2 states each level')
