"""Additional two-core example. Use the general checker from check33."""
from check33 import certificate
starts=[(0,10,11,20),(0,16,17,30),(0,14,21,27),(0,9,13,31),(0,19,24,28)]
color=[(0,1),(0,3),(0,1),(0,1),(2,3)]
B=[frozenset(x//16*16+(x+q)%16 for x in b) for b in starts for q in range(16)]
A={i for i in range(80) if i%4 in color[i//16]}
C={24,13,30,31,1,12,17,22,10,20,28,5}
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    assert len(A)==40
    costs=certificate(32,B,A,C,None)
    assert sum(costs)==553
