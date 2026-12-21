"""Build the two graph certificates by branching on the first undecided vertex."""
import json
from pathlib import Path

def graph(word):
    h = len(word)
    edges = []
    for i,t in enumerate(word):
        top = [i, (i+1)%h]
        bottom = [u+h for u in top]
        start = 2*(h+i)
        side = bottom if t == 'B' else top
        side[1:1] = [start,start+1]
        edges.append((i,i+h))
        for path in (top,bottom):
            edges.extend(zip(path,path[1:]))
    return sorted(tuple(sorted(e)) for e in edges)

def record(w):
    edges = graph(w)
    incident = [set() for _ in range(4*len(w))]
    for i,(a,b) in enumerate(edges):
        incident[a].add((i,b))
        incident[b].add((i,a))
    masks = []
    hist = [0]*(2*len(w)+1)
    def visit(vertices,free,m):
        if not vertices:
            hist[m.bit_count()] += 1
            masks.append(m)
            return
        x = min(vertices)
        left = vertices - {x}
        if all(y not in free for i,y in incident[x]):
            visit(left,free|{x},m)
        for i,y in incident[x]:
            if y in left:
                visit(left-{y},free,m+(1<<i))
    visit(set(range(len(incident))),set(),0)
    return dict(word=w,edges=edges,masks=sorted(masks),histogram=hist,total=len(masks))

if __name__ == '__main__':
    for w in ('BBBCC','BBBBB'):
        d = record(w)
        print(w,d['histogram'],d['total'])
        Path('certificates',w+'.json').write_text(json.dumps(d)+'\n')
