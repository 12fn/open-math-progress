# Face atlas construction by periodic operations on plane maps
import json,math,sys
def shift(a,x,y):return (a[0],a[1]+x,a[2]+y)
def base(s):
    if s=='S':return [[(0,0,0),(0,1,0),(0,1,1),(0,0,1)]]
    if s=='T':return [[(0,0,0),(0,1,0),(0,1,1)],[(0,0,0),(0,1,1),(0,0,1)]]
    if s=='E':return [[(0,0,0),(0,1,0),(1,0,0)],[(1,0,0),(0,1,0),(1,1,0)],[(1,0,0),(1,1,0),(0,1,1),(0,0,1)]]
    if s=='Q':
        def a(i,j):return (i%2+2*(j%2),i//2,j//2)
        F=[]
        for i in range(2):
            for j in range(2):
                A,B,C,D=a(i,j),a(i+1,j),a(i+1,j+1),a(i,j+1)
                F+= [[A,B,C,D]] if i!=j else ([[A,B,C],[A,C,D]] if not i else [[A,B,D],[B,C,D]])
        return F
    if s=='H':
        # deleted tri points, translations (3,1),(-1,2)
        def a(i,j):
            k=(i-3*j)%7
            return k-1,(2*(i-k)+j)//7,(-(i-k)+3*j)//7
        F=[[a(i,j) for i,j in [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]]]
        for k in range(7):
            for f in base('T'):
                g=[a(k+i,j) for _,i,j in f]
                if min(g)[0]>=0:F.append(g)
        return F
    op=s[0];F=base(s[1:])
    corners={}
    mid={}
    def point(u,v):
        l=min(u,v) if op=='m' else u
        _,x,y=l
        z=shift(u,-x,-y),shift(v,-x,-y)
        if op=='m':z=tuple(sorted(z))
        return mid.setdefault(z,len(mid)),x,y
    out=[]
    for t,f in enumerate(F):
        g=[]
        for j,(a,x,y) in enumerate(f):
            u=f[j];v=f[(j+1)%len(f)]
            corners.setdefault(a,{})[shift(v,-x,-y)]=(shift(f[j-1],-x,-y),(t,-x,-y))
            g.append(point(u,v))
            if op=='t':g.append(point(v,u))
        if op!='d':out.append(g)
    for a,c in sorted(corners.items()):
        z=next(iter(c));g=[]
        for _ in c:
            g.append(c[z][1] if op=='d' else point((a,0,0),z))
            z=c[z][0]
        out.append(g)
    return out
names=['tdT','tS','tmT','dT','mT','mmT','S','E','Q','H','T']
# tmT is truncated hexagonal? trunc kag gives 4,6,12
def shape(name):
    F=base(name)
    b=max(a for f in F for a,x,y in f)+1
    adj=[[]for _ in range(b)]
    for f in F:
        for (a,x,y),(c,u,v) in zip(f,f[1:]+f[:1]):adj[a].append((c,u-x,v-y))
    p=[(0,0)]*b
    for _ in range(400):
        p=[tuple((p[i][j]+sum(p[c][j]+(x,y)[j] for c,x,y in l))/(len(l)+1) for j in [0,1]) for i,l in enumerate(adj)]
        p=[(x-p[0][0],y-p[0][1])for x,y in p]
    return F,p
if __name__=='__main__':
    json.dump({n:base(n) for n in names},open('atlas.json','w'),indent=1)
    for n in names:
        print(n,len(shape(n)[1]),[len(f) for f in base(n)])
def strip(n,w,kind,Y,X):
    F,p=shape(n)
    shear=0 if n in ["dT","E","dE"] else -.5 if n.endswith(('T','E')) else .5 if n.endswith('H') else 0
    def xy(v):
        i,x,y=v
        b=p[i][1]+y
        return p[i][0]+x+shear*b,b
    def move(v):
        return shift(v,-math.floor(xy(v)[0]-X),0)
    def height(v):return math.floor(xy(v)[1]-Y)
    edges=set();apex=set()
    for f in F:
        h=math.floor(sum(xy(v)[1] for v in f)/len(f)-Y)
        for y in range(-5,w+6):
            for a,b in zip(f,f[1:]+f[:1]):
                a,b=shift(a,0,y),shift(b,0,y)
                if kind=='U':
                    if not 0<=y+h<w:continue
                else:
                    if not 0<=height(a)<w:continue
                    if height(b)<0:apex.add(move(a))
                    if not 0<=height(b)<w:continue
                i,j=move(a),move(b)
                d=b[1]-j[1]-a[1]+i[1]
                if d<0 or (d==0 and i>j):i,j,d=j,i,-d
                edges.add((i,j,d))
    V=sorted({u for e in edges for u in e[:2]}|apex,key=lambda v:(xy(v)[1],xy(v)[0]))
    if kind=="L" and len(V)!=w*len(p):return (999,999),None
    E=sorted((V.index(i),V.index(j),d)for i,j,d in edges)
    A=sorted(V.index(i) for i in apex)
    # select a sweep order to minimize frontier size and untested neighbours
    def cost(order):
        seen={j for i,j,d in E if d}
        todo=set(order)
        future=set()
        c=[]
        for k in order:
            seen.add(k)
            for i,j,d in E:
                if i==k and d:future.add(j)
                if not d and i==k and j in todo:seen.add(j)
                if not d and j==k and i in todo:seen.add(i)
            seen.remove(k);todo.remove(k)
            size=len(seen)+len(future)
            joins=sum(1 for i,j,d in E if (i in seen and j in (future if d else seen)) or (not d and i in future and j in future))
            c.append(2*size-joins)
        return max(c),sum(c)
    con=set(A or [0])
    for _ in V:
        for i,j,d in E:
            if not d and con.intersection([i,j]):con.update([i,j])
    if len(con)!=len(V) or max(d for i,j,d in E)!=1:return (999,999),None
    opts=[]
    for s in [-1,1]:
        for r in [0,.25,.55,1,1.5]:
            order=sorted(range(len(V)),key=lambda i:s*xy(V[i])[1]+r*xy(V[i])[0])
            opts.append((cost(order),order))
    c,order=min(opts)
    return c,[n,kind,w,[V[i] for i in order],sorted((order.index(i),order.index(j),d)for i,j,d in E),sorted(order.index(i)for i in A)]
def best(n,w,kind):
    opts=[strip(n,w,kind,y,x) for y in [.013,.22,.38,.57,.68,.84]for x in [.019,.32,.64]]
    return min(opts)
