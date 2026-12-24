"""The upper bounds: checks every exclusion, builds the transfer graph, finds and tests the potential, replays the cycle.

Sections 5 and 6 of the paper explain the files words_*.txt, runs_*.txt, cycle_*.txt and caps.txt.
Here m = 1 is the mode I (independent subsets) and m = 0 is the mode S (gaps tested one at a time)."""
from collections import deque
from fractions import Fraction
from pathlib import Path
def require(ok):
    if not ok:
        raise ValueError("certificate check failed")

def base(u):
    return ''.join(str(i%2)*int(c) for i,c in enumerate(u))

def read(name,m):
    return Path(f"{name}_{'SI'[m]}.txt").read_text().split()

def patterns(m):
    B=read('words',m)
    M=[]
    threshold=3
    for u in B:
        require(set(u)<={'0','1'} and u)
        p=next(k for k in range(1,len(u)+1) if u[k:]==u[:-k])
        threshold=min(threshold,Fraction(len(u),p))
    it=iter(read('runs',m))
    for x in it:
        u=next(it)
        a,b,p=(int(next(it)) for _ in range(3))
        require(len(x)==len(u) and set(u)<={'1','2'})
        require(all(c==d or c=='3' for c,d in zip(x,u)))
        require(m or sum(c+d=='32' for c,d in zip(x,u))<=1)
        w=base(u)
        require(min(a,b)>=0 and p>0)
        z=w[a:len(w)-b]
        require(z[p:]==z[:-p])
        threshold=min(threshold,Fraction(len(z),p))
        M.append(x)
    for words in (B,M):
        require(not any(s in t for s in words for t in words if s!=t))
    require(threshold==[Fraction(1541,660),Fraction(397,170)][m])
    print('binary',len(B),'run words',len(M),'minimum ratio',threshold)
    return B,M

def machine(bad,abc,shrink):
    # A state stores the longest suffix that is a proper prefix.
    bad=set(bad)
    words=sorted({t[:i] for t in bad for i in range(len(t))} | {""}, key=lambda t:(len(t),t))
    ids={v:i for i,v in enumerate(words)}
    def transition(v):
        while v:
            if v in bad:
                return -1
            if v in ids:
                return ids[v]
            v=v[1:]
        return 0
    rows=[tuple(transition(x+c) for c in abc) for x in words]
    if not shrink:
        return rows
    # Merge states with identical future languages, with blocked edges distinct.
    color=[0]*len(rows)+[-1]
    while True:
        classes={}
        new=[]
        for row in rows:
            key=tuple(color[j] for j in row)
            new.append(classes.setdefault(key,len(classes)))
        new.append(-1)
        if new==color:
            return list(classes)
        color=new

def graph(B,M,m):
    A=machine(B,'01',True)
    C=machine(M,'1234',False)
    def step(i,s):
        for a in s:
            i=A[i][a]
            if i<0:
                break
        return i
    states=[(0,(),0,0)]
    ids={states[0]:0}
    E=[]
    for s,T,c,v in states:
        row={}
        for t,w in enumerate(((c,),(c,c),(c,),(c,c))):
            u=C[v][t]
            if u<0:
                continue
            r=step(s,w)
            U={step(i,w) for i in T}
            if t>=2:
                edit=(c,c) if t==2 else (c,1-c,c)
                U.update(step(i,edit) for i in ((s,)+T if m else (s,)))
            if -1 in U or r<0:
                continue
            U.discard(r)
            dest=(r,tuple(sorted(U)),1-c,u)
            if dest not in ids:
                ids[dest]=len(states)
                states.append(dest)
            row[t]=ids[dest]
        E.append(row)
    return E

def verify(m,B,M,a,b,cycle):
    E=graph(B,M,m)
    weight=[-a,-2*a,(1 if m else 2)*b-a,b-2*a]
    # Start all potentials at zero. Verify all inequalities again afterwards.
    Q=deque(range(len(E)))
    waiting=set(Q)
    h=[0]*len(E)
    while Q:
        i=Q.popleft()
        waiting.remove(i)
        for c,j in E[i].items():
            x=h[i]+weight[c]
            if x>h[j]:
                require(x<10**7)
                h[j]=x
                if j not in waiting:
                    Q.append(j)
                    waiting.add(j)
    require(all(h[i]+weight[c]<=h[j] for i,row in enumerate(E) for c,j in row.items()))
    require(cycle and sum(weight[int(c)-1] for c in cycle)==0)
    s=0
    seen=set()
    while s not in seen:
        seen.add(s)
        for c in cycle:
            s=E[s][int(c)-1]
    if M:
        require(max(h)==[14720,138][m])
    print('states',len(E),'edges',sum(map(len,E)),'max potential',max(h),'mean',Fraction(a,b))

if __name__=='__main__':
    for m in (1,0):
        B,M=patterns(m)
        a,b=[(376,1379),(3,29)][m]
        verify(m,B,M,a,b,read('cycle',m)[0])
        for line in Path('caps.txt').read_text().splitlines():
            mode,H,K,a,b,c=line.split()
            if mode!='SI'[m]:
                continue
            threshold=Fraction(int(H),int(K))
            F=[s for s in B if any(Fraction(len(s),p)>=threshold and s[p:]==s[:-p]
                                   for p in range(1,len(s)+1))]
            print('below',threshold,end=' ')
            verify(m,F,[],int(a),int(b),c)
