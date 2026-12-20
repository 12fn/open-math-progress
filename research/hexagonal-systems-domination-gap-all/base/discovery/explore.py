from search import *
sts=list(product([-1,0],repeat=2))+[(1,0),(0,1),(1,1)]
Z=100
def tab(i,d):
    return [[min([sum(x) for t,x in local(False,d==None,d,i,s) if t==b],default=Z) for b in ([()] if d==None else sts)] for s in sts]
def step(i,d,p):
    return [min([Z]+[v+c for v,c in zip(p,r)]) for r in tab(i,d)]
def both(w):
    for i in [False,True]:
        a=step(i,None,[0])
        print(i,'F',a)
        for d in w[::-1]:
            a=step(i,d,a)
            print(i,d,a)
if __name__=='__main__':
    for i in [False,True]:
        for d in (0,1,2,None):
            print(i,d)
            for r in tab(i,d): print(*['-' if c==Z else c for c in r])
    both((0,1,1,1,1,1,1,1,0,1,1,2,0))
