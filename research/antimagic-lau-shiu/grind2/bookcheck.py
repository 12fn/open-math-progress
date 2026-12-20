"""Independent checks of the optional single-edge matching appendix."""
from itertools import permutations
from check import check

def run():
    # Literally enumerate possible copies and join disjoint label sets.
    parts={}
    for row in permutations(range(1,11),5):
        p,x,y,z,w=row
        colors=frozenset([p+x+z,p+y+w,x+y,z+w])
        if x+y!=z+w or len(colors)!=3:continue
        parts.setdefault(colors,set()).add(frozenset(row))
    if any(frozenset(range(1,11))-s in group for group in parts.values() for s in group):
        raise ValueError("unexpected three-colour book")
    from book import four
    for a in range(2,51,4):
        for m in range(max(3,a-1),64,2):check(a,1,m,four(a,m),4)
    for m in range(2,65,2):check(2,1,m,four(2,m),4)
    print("Verified the b=1 appendix examples and the (2,1,2) obstruction.")

if __name__=='__main__':run()
