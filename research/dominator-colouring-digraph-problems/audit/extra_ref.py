# connectedness matters; explicit reversal counterexample by hand; order-12 table row
import itertools
from check import c
def m(n,E): return min(c(n,[(e if x else e[::-1]) for x,e in zip(o,E)]) for o in itertools.product((0,1),repeat=len(E)))
print("m(3K2)",m(6,[(0,3),(1,4),(2,5)]),"m(K33)=2 so gap 2 >",(6-1)//3)
print("m(P3+P3)",m(6,[(0,1),(1,2),(3,4),(4,5)]))
D=[(0,1),(1,2),(1,3),(4,3)]; print("Cary Thm 8:",c(5,D),c(5,[(b,a) for a,b in D]))
half=[(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5)]
E=half+[(a+6,b+6) for a,b in half]+[(0,6),(1,7)]
print("order-12 edges left after deleting B:",[e for e in E if not set(e)&{2,3,8,9}])
