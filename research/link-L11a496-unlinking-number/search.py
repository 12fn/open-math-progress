"""Untrusted upper-witness finder. Use absolute crossing labels, sign for height."""
from itertools import combinations

# LinkInfo PD, crossing numbers 1 through 11 in listed order
pd = [(6,1,7,2),(12,4,13,3),(14,8,15,7),(16,10,17,9),(8,16,9,15),
      (22,17,19,18),(20,12,21,11),(10,20,11,19),(18,21,5,22),
      (2,5,3,6),(4,14,1,13)]
def words(changed):
    incoming = {}
    prev = {1:4, 5:18, 19:22}
    for i,(a,b,c,d) in enumerate(pd,1):
        x = -i if i in changed else i
        incoming[a] = -x
        incoming[b if prev.get(d,d-1) == b else d] = x
    return [[incoming[e] for e in edges] for edges in
            [range(1,5),range(5,19),range(19,23)]]

def reductions(ws):
    adj = {frozenset((w[i-1],x)) for w in ws for i,x in enumerate(w)}
    moves = set()
    for edge in adj:
        if len(edge)!=2:
            continue
        x,y = edge
        if x == -y:
            moves.add((abs(x),))
        if x*y>0 and {-x,-y} in adj:
            moves.add(tuple(sorted([abs(x),abs(y)])))
    for m in sorted(moves,key=lambda m:(len(m),m)):
        yield m, [[x for x in w if abs(x) not in m] for w in ws]
    # Try swapping the three sides of a triangle. This heuristic ignores
    # faciality, which has to be checked separately in the actual diagram.
    for tri in sorted(combinations(sorted(set(x for w in ws for x in w if x>0)),3)):
        sides = [e for e in adj if len(e)==2 and all(abs(x) in tri for x in e)]
        for edges in combinations(sides,3):
            if len(set.union(set(),*edges))!=6 or len({sum(x>0 for x in e) for e in edges})!=3:
                continue
            swaps = {x:y for e in edges for x in e for y in e if x!=y}
            yield tri, [[swaps.get(x,x) for x in w] for w in ws]

def find(ws,slides):
    if not any(ws):
        yield []
        return
    for move,rest in reductions(ws):
        if len(move)==3 and not slides:
            continue
        for result in find(rest,slides-(len(move)==3)):
            yield [move]+result

if __name__ == '__main__':
    for s in combinations(range(1,12),4):
        moves = sorted({tuple(m) for m in find(words(s),1)})
        if moves:
            print('Candidates, check disk conditions separately:', s, words(s))
            for m in moves:
                print(m)
            break
