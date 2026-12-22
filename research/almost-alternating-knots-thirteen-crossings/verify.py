"""Proof checker. No knot library, no search imports. Cyclic words of outgoing ports."""
import json,sys,collections

def require(test,why):
    if not test: raise ValueError(why)

def input_word(pd):
    out=[None]*(2*len(pd))
    for v,r in enumerate(pd):
        for i,x in enumerate(r):
            if r[i^2]==x%len(out)+1:
                require(out[x-1] is None,'duplicated incoming arc')
                out[x-1]=4*v+(i^2)
    require(None not in out,'bad orientation')
    return out

def edges(w):
    require(len(w)%2==0 and len(w)>0 and all(type(x)==int for x in w),'word type')
    require(sorted(x//4*2+x%2 for x in w)==list(range(len(w))),'strand coverage')
    E={}
    for a,b in zip(w,w[1:]+w[:1]):
        E[a]=b^2
        E[b^2]=a
    return E

def regions(w):
    E=edges(w)
    unseen=set(E)
    faces=[]
    while unseen:
        i=min(unseen)
        f=[]
        while i in unseen:
            unseen.remove(i)
            f.append(i)
            j=E[i]
            i=4*(j//4)+(j+1)%4
        require(i==f[0],'face closure')
        faces.append(f)
    require(len(faces)==len(w)//2+2,'not spherical')
    return faces

def same(x,y):
    # allow starting point and reversal of traversal, keeping port labels fixed
    if len(x)!=len(y):return False
    if y[0] not in x:x=[a^2 for a in reversed(x)]
    i=x.index(y[0])
    return x[i:]+x[:i]==y

def step(w,z):
    edges(w);edges(z)
    if len(w)<len(z):return '+'+step(z,w)
    size=3 if len(w)==len(z) else (len(w)-len(z))//2
    require(size in (1,2) or size==3 and len(w)==len(z),'size')
    for f in regions(w):
        V={i//4 for i in f}
        if len(f)!=size or len(V)!=size:continue
        if size>1 and len({i%2 for i in f})==1:continue
        if size<=2:
            result=[a-4*sum(v<a//4 for v in V) for a in w if a//4 not in V]
        else:
            result=w.copy()
            for a in f:
                i=w.index(a) if a in w else w.index(a^2)-1
                j=(i+1)%len(w)
                result[i],result[j]=w[j],w[i]
        if same(result,z):return str(size)
    raise ValueError('no legal move')

def count(pd,bit):
    pairs=collections.defaultdict(list)
    for r in pd:
        for i,x in enumerate(r):
            pairs[x].append(r[(i+1 if i%2==bit else i-1)%4])
    n=0
    while pairs:
        stack=[next(iter(pairs))]
        n+=1
        while stack:stack.extend(pairs.pop(stack.pop(),[]))
    return n

def endpoint(w,pd,flips):
    require(all(type(a)==int for r in pd for a in r) and all(len(r)==4 for r in pd),'PD format')
    require(sorted(sum(pd,[]))==sorted(list(range(1,len(w)+1))*2),'PD labels')
    for v,r in enumerate(pd):
        for j,a in enumerate(r):
            port=4*v+((j+2*(4*v in w))%4)
            expect=w.index(port^2)+1 if port not in w else (w.index(port)+1)%len(w)+1
            require(a==expect,'wrong final PD')
    regions(w)
    require(all(type(i)==int for i in flips) and len(flips) in (1,2) and len(set(flips))==len(flips),'switch count')
    def diff(S):return [((a%2)^(a//4 in S)^(j%2)) for j,a in enumerate(w)]
    require(len(set(diff([])))==2 and len(set(diff(flips)))==1,'alternation')
    s,t=count(pd,0),count(pd,1)
    require(0<len(pd)+2-s-t<=2*len(flips),'state genus')
    return s,t

def check(start,words,pd,flips):
    require(same(input_word(start),words[0]),'start PD')
    types=[step(w,z) for w,z in zip(words,words[1:])]
    return types,endpoint(words[-1],pd,flips)

def main():
    D=json.load(open('rows.json'))
    seen=set()
    with open('checked.tsv','w') as f:
        print('knot','moves','crossings','switch0','state0','state1',sep='\t',file=f)
        for l,r in zip(open('certs.jsonl'),open('ends.jsonl'),strict=True):
            k,W=json.loads(l)
            h,pd,X=json.loads(r)
            require(k==h and k not in seen,'name')
            seen.add(k)
            types,(s,t)=check(D[k][2],W,pd,X)
            print(k,','.join(types),len(pd),','.join(map(str,X)),s,t,sep='\t',file=f)
    print('Verified',len(seen))
if __name__=='__main__':main()
