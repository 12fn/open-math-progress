"""Failures with at most three states; and which admit a free/bound reading:
every x-edge free->bound, no constant edge free->bound, release at a constant rate from a bound state, start free."""
import itertools,sys
sys.dont_write_bytecode=True
import enum_own as O
for n in (1,2,3):
    for k in range(1,n+1):
        supp=tuple(range(k)); tot=par=phys=robust_phys=0; ex=[]
        for E in O.gen(n,supp):
            if not O.ok(n,E,supp): continue
            T,V,_=O.degs(n,E,supp); d=max(T)
            if len(T)>1 or not V<={d,d-1}: continue
            f=False
            for B in itertools.product((0,1),repeat=n):
                if any(B[s] for s in supp): continue
                if all((l==1 and B[a]==0 and b<n and B[b]==1) or (l==0 and ((b==n and B[a]==1) or (b<n and not(B[a]==0 and B[b]==1)))) for a,b,l in E): f=True
            robust_phys+=f
            if O.closed(n,E,0)+O.closed(n,E,1)==n: continue
            tot+=1; phys+=f; par+=any((a,b,1-l) in E for a,b,l in E); ex.append(E)
        print(n,supp,'robust with free/bound reading',robust_phys,'| failures',tot,'with parallel pair',par,'with free/bound reading',phys)
        for E in ex[:24]: print('   ',E)
