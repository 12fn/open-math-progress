from gen import *
random.seed(3);f=F
print('--- sharpness above 30 deg: triangles side 1, hexagons side 4 (n=6: Q=hex side l, D triangle side c)')
def cnt(m,S,N=3000):
    nb=len(m.pl);ws=list(product((0,1),repeat=nb)) if nb<=12 else [[random.randint(0,1) for _ in range(nb)] for _ in range(N)]
    return sum(S.solve(m.assum(dict(zip(m.pl,w)))) for w in ws),len(ws)
for t in (3,f(29,10),f(5,2),2,f(3,2),f(11,10)):   # c^2=t^2+3, l=4c irrational: use l rational >=4c
    c=math.sqrt(t*t+3);l=f(math.ceil(4*c*100),100)
    fk=uniform(6,l,1,t,(2,2));m=Gen(*fk);S=m.solver();a=cnt(m,S)
    print('theta',round(math.degrees(math.atan(math.sqrt(3)/t)),2),'l/c',float(l)/c,fk[1].count('D'),'D',len(m.pl),'P folds',a)
    fk=uniform(3,1*f(1),f(4)*0+1,t,(3,3))
print('--- Q triangle side l small, D hexagons side c=4l')
for t in (3,f(29,10),f(5,2),2,f(3,2)):
    c=math.sqrt(t*t+3);l=f(int(100*c/4),100)
    fk=uniform(3,l,1,t,(5,5));m=Gen(*fk);S=m.solver();a=cnt(m,S,500)
    print('theta',round(math.degrees(math.atan(math.sqrt(3)/t)),2),'c/l',c/float(l),fk[1].count('D'),'D',len(m.pl),'P folds',a)
print('--- squares same hand k<1')
for k in (1,f(99,100),f(9,10),f(1,2)):
    for l in (f(1,3),1,3,8):
        m=Gen(*uniform(4,l,1,k,(2,2)));S=m.solver();print('k',k,'l',l,cnt(m,S),end='; ')
    print()
