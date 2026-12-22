from enumerate_graphs import *
# all sizes (n0,2) and (n0,3): first Euclid failures over every connected graph
for m,R in ((2,range(2,81)),(3,range(3,33))):
    L=[]
    for n in R:
        U=subsets(m);b=-9
        for rows in comps(n,len(U)):
            rows=rows[canonical(rows,U)];ok,l,a,bb=evaluate(rows,U)
            s=scores(bb,a)[:,0];
            if s.max()>b:b=s.max();g=rows[ok][s.argmax()]+1
        if b>Hscore(m,n,True)[0]+1e-9:L.append((n,show(m,g) if len(L)<2 else ''))
    print("n1 =",m,"n0 in",R,"Euclid failures:",L)
