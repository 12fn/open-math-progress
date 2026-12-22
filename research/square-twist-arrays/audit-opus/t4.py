from gen import *
random.seed(5);f=F
print('--- squares same handedness, pleat width1')
for k in (1,f(11,10),f(3,2),3):
    for l in (f(1,50),f(1,3),1,f(3,2),f(7,3),10): run(f'k={k} l={l}',uniform(4,l,1,k,(4,4)),N=100,Ns=30)
print('--- (3,6),(6,3)')
for n,R in ((3,(4,4)),(6,(4,3))):
  for t in (3,f(7,2),6):   # w=1*sqrt3, theta=atan(sqrt3/t); 30deg at t=3
    for l in (f(1,10),1,f(5,2),4,30): run(f'n={n} t={t} l={l}',uniform(n,l,1,t,R),N=100,Ns=30)
print('--- mixed')
for rep in range(14):
    k=random.choice([f(1),f(1),f(3,2),f(2),f(9,8)]);m,n=random.choice([(3,3),(4,4),(4,5),(3,5)])
    H=[[random.choice((1,-1)) for _ in range(n)] for _ in range(m)]
    ex=random.choice([0,0,f(1,3),f(3,2)])
    run(f'mixed {["".join("+" if x>0 else "-" for x in r) for r in H]} k={k} d>={k+2+ex}',mixed(H,k,k+2+ex,k+2,0),N=150,Ns=40)
