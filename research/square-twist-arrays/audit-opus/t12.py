from gen import *
random.seed(77);f=F;tot=0;mx=0;lay=set()
for rep in range(80):
    k=random.choice([f(1),f(1),f(3,2),f(2),f(9,8),f(5,2)]);m,n=random.choice([(4,4),(5,5),(4,6),(6,4)])
    H=[[random.choice((1,-1)) for _ in range(n)] for _ in range(m)]
    if rep%4==0: H=[[(-1)**(j//2+i) for i in range(n)] for j in range(m)]
    g=Gen(*mixed(H,k,k+2+random.choice([0,0,f(1,3),f(3,2),f(1,17)]),k+2+random.choice([0,0,f(1,5),1]),0))
    for _ in range(60): g.verify({e:random.randint(0,1) for e in g.pl});tot+=1
    lay.add(g.stats['layers'])
print('80 mixed grids, words verified',tot,'max layers',sorted(lay))
