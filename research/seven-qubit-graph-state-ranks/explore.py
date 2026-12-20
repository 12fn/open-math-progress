from itertools import combinations
def data():
 for l in open('graphs.txt'):
    n,id,_,*edges=l.split()
    yield int(id), int(n), [tuple(map(int,e)) for e in edges]
def checks(n,edges):
    adj=[0]*n
    for a,b in edges:
        adj[a]|=1<<b
        adj[b]|=1<<a
    result={}
    for S in combinations(range(n),n//2+1):
        mask=sum(1<<s for s in S)
        valid=[]
        for i in range(1,1<<len(S)):
            x=z=0
            for j,s in enumerate(S):
                if i>>j&1: x|=1<<s; z^=adj[s]
            if z&~mask==0: valid.append(''.join('IXZY'[(x>>j&1)+2*(z>>j&1)] for j in range(n)))
        if len(valid)==1: result[valid[0]]=S
    return result
def conflict(a,b):return any(x!=y and 'I' not in [x,y] for x,y in zip(a,b))
