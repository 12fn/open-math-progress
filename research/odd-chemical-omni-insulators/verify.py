"""Small certificates. Run in the distribution directory."""
from check import require, check, read
from pathlib import Path

# order, edges, determinant, required girth, check planar rotation
claims={
 'cert/odd49':(49,61,-32,3,False),
 'cert/odd51':(51,65,32,3,False),
 'cert/odd59':(59,75,512,7,False),
 'cert/girth/odd61':(61,78,-512,7,False),
 'cert/odd61':(61,79,-32,3,True),
 'cert/odd63':(63,81,32,3,True),
 'cert/odd71':(71,89,32,4,True),
 'cert/odd73':(73,91,-32,4,True),
 'cert/odd97':(97,122,512,4,False)}
def verify(name,E,R):
    n,m,d,lower,planar=claims[name]
    require(not planar or R is not None,'missing rotation')
    info=check(E,n,R)
    require(info[1]==m and info[3]==d,'size or determinant')
    N=[set() for _ in range(n)]
    for u,v in E:
        N[u].add(v)
        N[v].add(u)
    def distances(s,deleted=None,ban=None):
        queue=[s]
        D={s:0}
        for u in queue:
            for v in N[u]:
                if v!=deleted and v not in D and (u,v)!=ban:
                    queue.append(v)
                    D[v]=D[u]+1
        return D
    if n!=97:
        for u in range(n):
            require(len(distances((u+1)%n,u))==n-1,'cut vertex')
    girth=min(1+distances(u,ban=(u,v)).get(v,n) for u,v in E)
    require(girth>=lower,'girth')
    print(name,info,'girth',girth,'rotation' if planar else '')
def table(lines):
    N=[set() for i in range(49)]
    for i,j in read('cert/odd49.edges'):
        N[i].add(j)
        N[j].add(i)
    C=[]
    for row in lines:
        u,ns,c=row.split()
        require(int(u)==len(C) and list(map(int,ns.split(',')))==sorted(N[int(u)]),'table labels')
        require(len(c)==49 and set(c)<=set('abcdefghijklmnopq'),'table format')
        C.append([ord(x)-ord('i') for x in c])
    require(len(C)==49,'table rows')
    for i in range(49):
        require(C[i][i]==0,'table diagonal')
        for j in range(49):
            require(sum(C[k][j] for k in N[i])==4*(i==j),'table product')
if __name__=='__main__':
    for name,(_,_,_,_,p) in claims.items():
        verify(name,read(name+'.edges'),read(name+'.rot') if p else None)
    table(Path('cert/odd49.table').read_text().splitlines())
