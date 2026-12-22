"""Bound the best possible universal gap from above, and check the ten
examples used in CONJECTURES.md."""
from metrics import *
from topology import decode
def example(c,size=10):
    v,d=constants()
    T=decode(c['signature'])
    n=count(T)
    require(len(orbit(T,0,[0]))==4*n,'one vertex')
    signs={0:1}
    todo=[0]
    while todo:
        i=todo.pop()
        for f in V:
            j,p=T[i,f]
            z=-signs[i]*(-1)**sum(p[a]>p[b] for a,b in combinations(V,2))
            if j not in signs:
                todo.append(j)
                signs[j]=z
            require(signs[j]==z,'orientation')
    require(len(signs)==n,'connected')
    for i in range(n):
        for a,b in combinations(V,2):
            j,x,y,f=i,a,b,next(f for f in V if f not in (a,b))
            for _ in range(12*n):
                j,p=T[j,f]
                x,y,f=p[x],p[y],6-p[x]-p[y]-p[f]
                if j==i and {x,y}=={a,b}:break
            require((j,x,y)==(i,a,b),'reversed edge')
    degrees=[]
    for i in range(n):
        for a,b in combinations(V,2):
            local=orbit(T,i,[a,b])
            if (i,(a,b))==min(local):degrees.append(len(local))
    require(sorted(degrees)==[5]+[6]*(n-2)+[7],'degrees')
    volume=geometry(T,c['angles'])
    gap=n*v-volume
    require(n==size and 0<gap<v,'minimum')
    for x,key in [(volume,'volume'),(gap,'gap')]:
        require(c[key]<x*10**12<c[key]+1,'interval')
    return volume,gap
def family(cs):
    require(len(cs)==10,'count')
    for j in range(0,10,2):
        m=6*(j//2+1)
        lo,hi=sorted(example(c,m)[1] for c in cs[j:j+2])
        require(lo<hi,'distinct')
        if j:require(a<lo and hi<b and 25*(hi-lo)<b-a,'nesting')
        a,b=lo,hi
        print(m,lo,hi)
if __name__=='__main__':
    print(example(json.loads((ROOT/'example.json').read_text())))
    family(json.loads((ROOT/'family.json').read_text()))
