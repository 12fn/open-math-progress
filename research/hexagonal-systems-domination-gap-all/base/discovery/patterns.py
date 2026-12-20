from explore import *
def offset(a): return min(min(a[:6]),a[6]+1)
def normalized(a):
    return tuple(v-offset(a) if v<Z else Z for v in a)
def advance(p,d):
    q= [step(i,d,a) for i,a in enumerate(p)]
    assert offset(q[0])==offset(q[1]),(p,d,q)
    return tuple(map(normalized,q))
def end(p):
    return tuple(min(x for x in a[:6]) for a in p)
p0=advance([[0],[0]],None)
def walk(t):
    seen={p0:''}
    for c in range(t+1):
        todo=list(seen)
        for p in todo:
            q=advance(p,1)
            if q not in seen:
                todo.append(q)
                seen[q]='S'+seen[p]
        print(c,len(seen))
        for p in seen:
            print(seen[p],*p,end(p))
        if c==t:break
        for p in list(seen):
            for d in [0,2]:
                q=advance(p,d)
                if q not in seen:seen[q]='AR'[d//2]+seen[p]
if __name__=='__main__':walk(3)
