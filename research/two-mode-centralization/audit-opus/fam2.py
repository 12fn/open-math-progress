# numerical map of H's failures (Euclid, all vertices) for n0 near or above n1, using
# trees: root ~ w_1..w_{n1-1}; u_1 ~ w_1,w_n1; e further leaves on w_n1, the rest spread evenly on w_1..w_{n1-1}
from fam import *
def F(e):
    def f(n0,n1):
        nb=[[0] for _ in range(n1-1)]+[[]]
        nb[0].append(1);nb[-1].append(1)
        for i in range(2,2+e): nb[-1].append(i)
        load=[1]+[0]*(n1-2)
        for i in range(2+e,n0):
            j=min(range(n1-1),key=lambda t:(load[t],t));load[j]+=1;nb[j].append(i)
        return nb
    return f
out={}
for n0 in range(2,41):
    w=[]
    for n1 in range(3,n0+14):
        h=sc(H,n0,n1)[0]
        if max((sc(F(e),n0,n1)[0]-h) for e in range(0,min(n0-1,14)))>1e-9: w.append(n1)
    print(n0,"smallest n1 beaten:",w[0] if w else None,"contiguous" if w and w==list(range(w[0],n0+14)) else w)
