"""Complete check of all inequalities given the six generated data files."""
if not __debug__:raise RuntimeError('Do not run with optimization')
from scan import *
from events import fold,vel,specials
def check():
 r=[limits(i) for i in range(6)]
 assert r[0][0]==0 and all(r[i][1]==r[i+1][0] for i in range(4))
 # e^2=h^3/2, so h<h(e) is the same as h^3<2e^2
 def below(h,e):return h**3*e.denominator**2<2*e.numerator**2*10**24
 assert below(76070117,r[4][1])
 assert not below(130802935,r[5][0])
 assert below(131808047,r[5][1])
 for x,sgn in [(Z,-1),(box(Q(1,5)),1)]:
  r=test(5,x)
  assert r[6].sign()==sgn
  assert (r[0]+1).sign()==1 and (r[1]-1).sign()==-1
  print("upper slab x",x,"s1 in thousandths",r[6].short(3))
 certify()
 fold();vel();specials()
 print('Events use outward bounds in millionths. Harmonic x and k use trillionths.')
 res=[scan(i) for i in range(6)]
 assert [a for a,_ in res]==[limits(i) for i in range(6)] and sum(m for _,m in res)==614
 print('PASS all new interval checks')
if __name__=='__main__':check()
