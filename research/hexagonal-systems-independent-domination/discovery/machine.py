from trans import *
def small(i):
    nod=[p0[i]]
    G={}
    for j,p in enumerate(nod):
        a=[]
        for d in [1,0,2]:
            q=step(i,d,p)
            if normalized(q) not in nod:nod.append(normalized(q))
            a.append((nod.index(normalized(q)),offset(q)-1))
        G[j]=a
    code='00ABBACTLRDD' if i==0 else '00ABBACLRD'
    return {code[j]: [(code[k],a) for k,a in z] for j,z in G.items()}
g,h=map(small,[0,1])
def pair(p):
    return [(''.join([x,y]),j-i)for (x,i),(y,j) in zip(g[p[0]],h[p[1]])]
def connected():
    todo=['00']
    for p in todo:
        for q,d in pair(p):
            if q not in todo:todo.append(q)
    return todo
if __name__=='__main__':
    print(g,h)
    for p in connected():print(p,*pair(p))
