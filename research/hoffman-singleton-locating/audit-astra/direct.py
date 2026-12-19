"""Direct locating CNF. Optional pinning for the positive control."""
from graph import V,N,E,witness
from itertools import combinations
from sys import argv

def make(k,pin=False,order=True):
    K=range(k)
    def X(u,i): return k*u+i+1
    def Y(u,i): return X(u,i)+50*k
    clauses=[]
    def add(*args): clauses.append(' '.join(map(str,args))+' 0')
    for u in V:
        add(*(X(u,i) for i in K))
        for i,j in combinations(K,2):
            add(-X(u,i),-X(u,j))
        for i in K:
            if order and not pin and i:
                add(-X(u,i),*(X(v,i-1) for v in range(u)))
            add(-Y(u,i),*(X(v,i) for v in sorted(N[u])))
            for v in sorted(N[u]):
                add(Y(u,i),-X(v,i))
            add(-Y(u,i),-X(u,i)) # proper
    for i in K: add(*(X(v,i) for v in V))
    top=100*k
    for u,v in combinations(V,2):
        if v in N[u]: continue
        ds=[]
        for j in K:
            top+=1
            ds.append(top)
            add(-top,Y(u,j),Y(v,j))
            add(-top,-Y(u,j),-Y(v,j))
        for i in K:
            add(-X(u,i),-X(v,i),*ds)
    if pin:
        for u,i in enumerate(witness()): add(X(u,i))
    print('p cnf',top,len(clauses))
    print(*clauses,sep='\n')
if __name__=='__main__': make(int(argv[1]),len(argv)>2)
