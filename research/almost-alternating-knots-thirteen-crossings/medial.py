from filter import parse
import subprocess,json,sys,collections
class Kauffman:
    def __init__(self):
        self.p=subprocess.Popen(['./kcheck'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def values(self,flat,f):
        print(len(flat)//4,f,*flat,file=self.p.stdin,flush=True)
        vals=list(map(int,self.p.stdout.readline().split()))
        if len(vals)!=2:raise ValueError('F protocol')
        return set(vals)
    def close(self):
        self.p.stdin.close()
        if self.p.wait():raise ValueError('F failed')

class Q:
    def __init__(self):
        self.p=subprocess.Popen(['./qpoly'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def value(self,flat,f):
        print(len(flat)//4,f,*flat,file=self.p.stdin,flush=True)
        return int(self.p.stdout.readline())
    def close(self):
        self.p.stdin.close()
        if self.p.wait():raise ValueError('Q failed')

def medial(v,E,order):
    # Replace parallel edges consecutively and in reverse at the other end.
    slots=[{} for _ in range(v)]
    n=sum(E.values())
    start=0
    for (a,b),d in E.items():
        slots[a][b]=[4*i for i in range(start,start+d)]
        slots[b][a]=[4*i+2 for i in reversed(range(start,start+d))]
        start+=d
    pd=[0]*(4*n)
    label=0
    for i,L in enumerate(order):
        if sorted(L)!=sorted(slots[i]):raise ValueError('bad rotation')
        p=sum([slots[i][j] for j in L],[])
        for a,b in zip(p,p[1:]+p[:1]):
            label+=1;pd[a+1]=pd[b]=label
    # independent spherical rotation test on the medial diagram
    seen={};other={}
    for i,a in enumerate(pd):
        if a in seen:
            j=seen[a];other[j]=i;other[i]=j
        seen[a]=i
    faces=0
    while other:
        i=next(iter(other))
        faces+=1
        while i in other:
            j=other.pop(i)
            i=j//4*4+(j+1)%4
    if faces!=n+2:raise ValueError('bad embedding')
    return pd

def nonplanar(E,proof):
    a={}
    def join(i,j):
        if i==j or j in a.get(i,()):raise ValueError('not a subdivision')
        a.setdefault(i,set()).add(j)
        a.setdefault(j,set()).add(i)
    for i,j in proof['edges']:
        if (min(i,j),max(i,j)) not in E:raise ValueError('absent edge')
        join(i,j)
    for i in list(a):
        if len(a[i])==2:
            u,w=a.pop(i)
            a[u].remove(i);a[w].remove(i)
            join(u,w)
    if len(a)==5 and all(len(b)==4 for b in a.values()):return
    if len(a)==6:
        A=next(iter(a.values()));B=set(a)-A
        if len(A)==3 and all(a[i]==(B if i in A else A) for i in a):return
    raise ValueError('not K5 or K3,3')

def survivors(D,paths):
    R=json.load(open('planes.json')); Qp=Q();F=Kauffman()
    target={};computed={};cnt=collections.Counter();unresolved=set()
    try:
        for path in paths:
            v=int(path[1:])
            for l in open(path):
                k,t,E=parse(v,l);k=k.split('/')[0]
                order=R[str(v)+'-'+l.split()[2]]
                if type(order)==dict:
                    nonplanar(E,order)
                    cnt['nonplanar']+=1
                    continue
                if t or sum(E.values())>32:
                    cnt['inconclusive']+=1;unresolved.add(k)
                    continue
                if k not in target:target[k]=Qp.value(sum(D[k][2],[]),0)
                key=tuple(E.items())
                if key not in computed:computed[key]=Qp.value(medial(v,E,order),1)
                if computed[key]==target[k]:
                    left=F.values(medial(v,E,order),1)
                    right=F.values(sum(D[k][2],[]),0)
                    if left & right:
                        print('Q and F collision',path,l.strip(),flush=True)
                        cnt['same']+=1;unresolved.add(k)
                    else:cnt['F']+=1
                else:cnt['different']+=1
            print('through',v,cnt,flush=True)
    finally:Qp.close();F.close()
    return unresolved
if __name__=='__main__':
    print(survivors(json.load(open('rows.json')),sys.argv[1:]))
