# Written by the referee. Saturation tested straight from the definition: all ten-subsets, all ten rotations.
import itertools,sys
PAT=[(0,4),(1,2),(3,8),(5,6),(7,9)]
def rots():
    return [[((a+r)%10,(b+r)%10) for a,b in PAT] for r in range(10)]
R=rots()
def missing_sets(n,adj):
    single=set(); full=False
    for S in itertools.combinations(range(n),10):
        for r in R:
            miss=None
            for a,b in r:
                x,y=S[a],S[b]
                if not adj[x][y]:
                    if miss is not None: break
                    miss=(min(x,y),max(x,y))
            else:
                if miss is None: return True,None
                single.add(miss)
    return False,single
def check(n,core,missing):
    adj=[[False]*n for _ in range(n)]
    for i in range(core):
        for j in range(core):
            if i!=j and (min(i,j),max(i,j)) not in missing: adj[i][j]=True
    e=sum(map(sum,adj))//2
    full,s=missing_sets(n,adj)
    if full: return e,'CONTAINS COPY'
    non={(i,j) for i in range(n) for j in range(i+1,n) if not adj[i][j]}
    return e,('SATURATED' if s==non else 'fails at %s'%sorted(non-s)[:5])
if __name__=='__main__':
    mine={tuple(map(int,x.split(','))) for x in "0,1 0,2 0,6 0,9 1,3 1,4 1,5 1,7 1,8 1,10 2,4 2,6 3,6 3,7 3,9 4,6 4,8 4,10 5,7 5,8 6,10 7,9 7,10 8,10".split()}
    for n in (11,12,13): print('another 31-edge host',n,check(n,11,mine),flush=True)
    d2={(min(i,(i+2)%10),max(i,(i+2)%10)) for i in range(10)}
    for n in (10,11,12,13,14): print('d2 core',n,check(n,10,d2),flush=True)
