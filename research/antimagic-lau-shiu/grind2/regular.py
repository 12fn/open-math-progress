"""Odd replication on a regular member of the family (Section 10)."""
from ranks import magic

def repeat(b,rows,h):
    if h<1 or h%2==0:raise ValueError("need positive odd replication")
    m=2*b-1
    for start in range(0,len(rows),b):
        for l,triple in enumerate(magic(h)):
            levels=list(triple)+[l,h-1-l]*((b-3)//2)
            for i,k in enumerate(levels):
                r=rows[start+i]
                out=[(r[0]-1)*h+k+1]
                for j in range(m):
                    for side in (0,1):
                        z=(h-1-k) if j==0 or (j%2)^side else k
                        out.append((r[1+2*j+side]-1)*h+z+1)
                yield out
