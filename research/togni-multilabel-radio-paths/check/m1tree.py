import sys
sys.setrecursionlimit(10000)
def run(k,S,N):
    cnt=0
    def search(fuel,recent):
        nonlocal cnt; cnt+=1
        if fuel==0: return True
        for c in range(S):
            if all(abs(c-r)+(j+1)>=k+1 for j,r in enumerate(recent)):
                if search(fuel-1,([c]+recent)[:k]): return True
        return False
    r=search(N,[]); return r,cnt
for k,S in [(3,7),(4,12),(5,17),(6,24)]:
    for N in range(2,80):
        r,cnt=run(k,S,N)
        if not r: print("k",k,"labels",S,"(span",S-1,") first infeasible n =",N,"search nodes",cnt); break
