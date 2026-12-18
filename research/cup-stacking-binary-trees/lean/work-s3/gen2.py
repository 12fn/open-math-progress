vs=[(),(0,),(1,),(0,0),(0,1),(1,0),(1,1)]
def dist(p,q):
    i=0
    while i<len(p) and i<len(q) and p[i]==q[i]: i+=1
    return len(p)+len(q)-2*i
start=(1,)*7; seen={start}; st=[start]
while st:
    c=st.pop()
    for a,u in enumerate(vs):
        for b,v in enumerate(vs):
            if c[a] and c[b] and dist(u,v)==c[a]:
                d=list(c); d[b]+=c[a]; d[a]=0; d=tuple(d)
                if d not in seen: seen.add(d); st.append(d)
S=sorted(seen); print(len(S), (7,0,0,0,0,0,0) in S)
open('S2.txt','w').write("[" + ",\n  ".join("["+",".join(map(str,c))+"]" for c in S) + "]")
