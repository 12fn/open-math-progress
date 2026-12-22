"""Direct normal play with lexicographic payoffs. No nim-sum or winning-move test."""
from functools import cache

@cache
def play(s):
    # (does the player to move win?, how many does that player collect?)
    if not s:
        return False,0
    best=(False,0)
    for i,x in enumerate(s):
        rest=s[:i]+s[i+1:]
        for y in range(x):
            w,take=play(tuple(sorted(rest+(y,))) if y else rest)
            best=max(best,(not w,sum(s)-take))
    return best

def value(s):
    w,take=play(s)
    return sum(s)-2*take if w else 2*take-sum(s)
if __name__=='__main__':
    for pos,v in [((3,4,7),6),((1,2,4,7),8),((12,20,24),38),((4,8,20,24),36),
                  ((17,18,20),5),((1,16,18,20),1),((24,40,48),90),((8,16,40,48),80),
                  ((24,41,49),90),((8,16,41,49),88)]:
        print(pos,play(pos),'V',value(pos),flush=True)
        assert value(pos)==v
    print(play.cache_info())
