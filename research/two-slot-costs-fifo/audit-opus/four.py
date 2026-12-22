import sys,time
from fractions import Fraction as F
from game import build,admissible,value
n=int(sys.argv[1])
for s in sys.argv[2:]:
    w=F(s);t=time.time();L,E=build(n,w,False)
    print('w',w,'pages',n,'states',len(L),'t',round(time.time()-t),flush=True)
    for name,R in (('FIFO',3*(1+w)/4),('five',1+2*w/3),('(3+w)/2',(3+w)/2)):
        print('  ',name,R,admissible(L,E,n,w,R,200),flush=True)
    if w>3: print('   value in',[float(x) for x in value(L,E,n,w,F(2),3*(1+w)/4,9,100)],flush=True)
