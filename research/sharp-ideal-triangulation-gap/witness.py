"""Verification of example.json, using bounds.py arithmetic."""
import topology as top
from itertools import combinations
from bounds import angle, add, div, times, neg, U, Q, V, require, TARGET
import json

def topology(T):
    n = top.count(T)
    require(n==10 and len(top.orbit(T,0,[0]))==4*n,'one vertex')
    sign = {0:1}
    queue = [0]
    for i in queue:
        for f in top.V:
            j,p = T[i,f]
            s = -sign[i]*(-1)**sum(p[a]>p[b] for a,b in combinations(top.V,2))
            if j not in sign:
                sign[j] = s
                queue.append(j)
            require(sign[j]==s,'orientation')
    require(len(queue)==10,'connected')
    orbits = []
    for i in queue:
        for a,b in combinations(top.V,2):
            e = top.orbit(T,i,(a,b))
            if min(e)!=(i,(a,b)): continue
            orbits.append(e)
            j,x,y,f = i,a,b,next(k for k in top.V if k not in (a,b))
            for _ in e:
                j,p = T[j,f]
                x,y,f = p[x],p[y],6-p[x]-p[y]-p[f]
            require((j,x,y)==(i,a,b),'reversal')
    require(sorted(map(len,orbits))==[5]+8*[6]+[7],'degrees')
    return orbits

def system(n,orbits):
    rows = []
    for i in range(n):
        rows.append([int(j//3==i) for j in range(3*n)]+[1])
    for e in orbits:
        r = [0]*(3*n)+[2]
        for t,(x,y) in e:
            r[3*t+(x^y)-1] += 1
        rows.append(r)
    return rows

def reduction(rows):
    M = [list(map(Q,row)) for row in rows]
    pivot = {}
    for j in range(len(M[0])-1):
        k = len(pivot)
        i = next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None: continue
        M[k],M[i] = M[i],M[k]
        v = M[k] = [x/M[k][j] for x in M[k]]
        for h,w in enumerate(M):
            if h!=k and w[j]:
                M[h] = [x-w[j]*y for x,y in zip(w,v)]
        pivot[j] = k
    return {j:M[k] for j,k in pivot.items()}

def volume(rows,seed):
    """Use strict concavity on a small ball."""
    piv = reduction(rows)
    free = [j for j in range(len(seed)) if j not in piv]
    require(len(seed)==len(rows[0])-1 and len(free)==len(seed)//3+1,'dimension')
    z = [Q(y,10**14) for y in seed]
    for i,w in piv.items():
        z[i] = w[-1]-sum(w[j]*z[j] for j in free)
    require(all(sum(a*b for a,b in zip(row,z))==row[-1] for row in rows),'angles')
    require(all(Q(51,1000)<x<1 for x in z),'interior')
    values = [angle(x) for x in z]
    vol = (0,0)
    for _,v,d in values: vol = add(vol,v)
    # Directional derivatives per radian in each free variable
    residual = 0
    for j in free:
        g = values[j][2]
        for i,w in piv.items():
            g = add(g,div(times(-w[j].numerator,values[i][2]),w[j].denominator))
        residual += max(map(abs,g))
    require(residual*10**7<U,('residual',residual))
    return add(vol,(0,-(-50*residual**2//U)))

def check():
    with open('example.json') as f:
        ex = json.load(f)
    require(ex['signature']=='kLvALAQkcffegijihjjqlpqcctgwlm','example')
    T = top.decode(ex['signature'])
    vol = volume(system(10,topology(T)),ex['angles'])
    gap = add(times(10,V),neg(vol))
    for a,x in [(10061249075905,vol),(88166988190,gap)]:
        require(a*10**12<x[0]<=x[1]<(a+1)*10**12,'witness interval')
    require(8816698819086938428*10**4<gap[0]<=gap[1]<8816698819086938429*10**4<TARGET,'witness')
    return gap

if __name__=='__main__':
    print(check())
