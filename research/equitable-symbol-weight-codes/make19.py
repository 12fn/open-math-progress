from pathlib import Path
def get(name):
    return [list(map(int,l.split())) for l in Path('seeds/'+name+'.txt').read_text().splitlines()]

def classes():
    I=get('star19')
    T=get('partial19')
    H=[1,7,11]
    for k in range(4):
        cells=[]
        for h in H:
            for i,(r,*p) in enumerate(I):
                delta=(1-i*2) if i<2 and k<3 and h==H[k] else 0
                cells.append(((r+delta)*h%19,[((x+delta)*h%19,0 if y==0 else 1+(y-1+k)%4) for x,y in zip(p[::2],p[1::2])]))
        if k==3:cells.append((0,[(0,y) for y in range(5)]))
        else:cells.append((0,[(H[k]*(18 if j==0 else int(j==1+k))%19,j) for j in range(5)]))
        yield cells
    for r,*p in T[1:]:
        for j,h in enumerate(H):
            yield [(r*h%19,[(p[y if y in (0,4) else 1+(y-1-j)%3]*h%19,y) for y in range(5)])]

def matrix(B):
    for i,c in enumerate(B):
        for a in range(19 if i<4 else 1):
            col=[None]*95
            for r,b in c:
                for s in ([a] if i<4 else range(19)):
                    for x,y in b:
                        col[19*y+(x+s)%19]=(r+s)%19
            yield col

if __name__=='__main__':
    Path('near19.txt').write_text(''.join(' '.join(map(str,w))+'\n' for w in zip(*matrix(classes()))))
