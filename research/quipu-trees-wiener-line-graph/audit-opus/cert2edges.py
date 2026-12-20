"""Convert a sweep certificate to an edge list (own parser) for bfs2/peel."""
import sys
rows=open(sys.argv[1]).read().split('\n')
b=int(rows[0].split()[0]); hdr=list(map(int,rows[0].split()))
adj=[]; E=[(i,i+1) for i in range(b-1)]; nxt=b
for i in range(b):
    f=list(map(int,rows[1+i].split())); assert f[0]==len(f)-1
    for l in f[1:]:
        prev=i
        for _ in range(l): E.append((prev,nxt)); prev=nxt; nxt+=1
print(nxt); [print(u,v) for u,v in E]
print("header",hdr,file=sys.stderr)
