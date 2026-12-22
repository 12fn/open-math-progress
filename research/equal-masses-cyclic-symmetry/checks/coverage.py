"""Check the scope, two different minima, example data and failure cases."""
from pathlib import Path
from check import D, I, R, point, verify


def require(ok):
    if not ok:
        raise ArithmeticError("coverage check failed")


rows = [line.split() for line in Path('witnesses.txt').read_text().splitlines()]
cases = [tuple(map(int, r[:4])) for r in rows]
require({k for k,m,s,c in cases if s and not c} == set(range(2,11)))
require({k for k,m,s,c in cases if s and c} >= set(range(11,41)))
require(sum(s for _,_,s,_ in cases) == 49)
require({k for k,m,s,c in cases if not s and not c} == set(range(2,8)))
require(cases[:2] == [(2,6,1,1)]*2)
require({(3,6,1,1),(5,4,1,0),(6,4,1,0)} <= set(cases))


def boxes(i):
    coords = [point(x)+I(-R,R) for x in rows[i][4:]]
    return list(zip(coords[::2],coords[1::2]))


require(any((x*x+y*y).u < D for x,y in boxes(0)))
require(all((x*x+y*y).l > D for x,y in boxes(1)))
require(cases[7] == (5,4,1,0))
for (x,y),r in zip(boxes(7),[2067,901,2129,2709]):
    radius = (x*x+y*y).sqrt()
    require(abs(2000*radius.l-2*r*D)<D and abs(2000*radius.u-2*r*D)<D)
x,y = boxes(7)[1]
a,b = x,y
for _ in range(4):
    a,b = a*x-b*y,a*y+b*x
require(422*D < 1000*b.l <= 1000*b.u < 423*D)
print('Coverage, 13-body inequivalence and 20-body example pass')

for i in (0,3,7,49):
    row = rows[i]
    for j, values in [(4,['10']), (6,row[4:6]), (3,[str(1-int(row[3]))]),
                      (2,[str(1-int(row[2]))])]:
        bad = row.copy()
        bad[j:j+len(values)] = values
        try:
            verify(' '.join(bad))
        except ValueError:
            continue
        raise ArithmeticError("altered record accepted")
print("Rejected 16 altered records")
