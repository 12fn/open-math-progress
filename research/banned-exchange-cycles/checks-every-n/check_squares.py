# Lemma 19 on four agents plus single-agent excursions: swap ring a~c~b~d~a, not full, every arc of the two diagonals has a witness
import sys; from w1 import *
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
def main():
    sw=[(0,2),(2,1),(1,3),(3,0)]; fs=[F for F in fams(sw,[]) if len(F)<20]; print('families',len(fs)); left=[len(fs)]
    for e in [(0,1),(1,0),(2,3),(3,2)]:
        P=[Pat(c) for c in patterns(e) if max(c)>3]
        fs=[F for F in fs if any(any(q[i-1]==e[0] and q[i]==e[1] for i in range(len(q))) for q in F) or any(p.ok(F) for p in P)]
        print(e,len(fs),flush=True); left.append(len(fs))
    assert left==[35,15,5,1,0],left            # no family is left
main()
