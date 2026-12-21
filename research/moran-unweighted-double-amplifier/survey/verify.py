"""Optional two-arm experiment. Standalone, unbounded integers, no solver imports."""
import sys
from fractions import Fraction
from pathlib import Path

S = 10**13
unit = 10**9


def fail(msg):
    sys.exit("REJECT " + msg)


def verify(path, leaf, length):
    n = 2*length+7+leaf
    V = range(n)
    a = [set() for _ in V]
    def edge(x,y):
        if x == y or y in a[x]:
            fail("graph")
        a[x].add(y)
        a[y].add(x)
    if leaf:
        edge(0,1)
    for end in (n-length-6,n-3):
        edge(0,end-length)
        for v in range(end-length,end+2):
            edge(v,v+1)
        edge(end,end+2)
    deg = list(map(len,a))
    if not all(x in (1,2,3) for x in deg):
        fail("degree")
    gains = []
    with open(path,"rb") as f:
        for lower in [True,False]:
            for bd in [True,False]:
                H = [list(map(int,f.readline().split())) for _ in V]
                if not all(len(row)==n for row in H):
                    fail("shape")
                w = [6//x for x in deg] if bd else deg
                q = [{u:6//deg[u if bd else v] for u in a[v]} for v in V]
                out = [sum(row.values()) for row in q]
                for i in V:
                    if H[i][i]:
                        fail("diagonal")
                    for j in range(i):
                        if H[i][j]!=H[j][i] or H[i][j]<0:
                            fail("symmetry or sign")
                        if bd:
                            A = w[i]*q[i].get(j,0)
                        else:
                            A = sum(6//deg[k] for k in a[i].intersection(a[j]))
                        delta = S*A - (out[i]+out[j])*H[i][j]
                        for k in a[i]:
                            delta += q[k][i]*H[k][j]
                        for k in a[j]:
                            delta += q[k][j]*H[k][i]
                        if (delta if lower else -delta) <= 0:
                            fail(f"drift {path.name} {lower} {bd} {i} {j}")
                g = Fraction(sum(map(sum,H)),n*S*sum(w))-Fraction(n-(1 if bd else 2),2*n)
                gains.append(g)
        if f.read():
            fail("trailing data")
    result = []
    for lo,hi in zip(gains[:2],gains[2:]):
        if lo>hi:
            fail("interval")
        result.extend([lo*unit//1,-((-hi*unit)//1)])
    return result


if __name__=="__main__":
    folder = Path(sys.argv[1])
    print("leaf\tlength\tBd_lo\tBd_hi\tdB_lo\tdB_hi")
    for leaf,lengths in [(1,[*range(121),150,180,200,240,300]),(0,range(121))]:
        for length in lengths:
            vals = verify(folder/f"{leaf}_{length}",leaf,length)
            print(leaf,length,*vals,sep="\t")
