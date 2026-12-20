from patterns import *
def go(p,d):
    q=[step(i,d,a) for i,a in enumerate(p)]
    return tuple(map(normalized,q)),offset(q[0]),offset(q[1])
def allstates():
    todo=[p0]
    names={p0:''}
    for p in todo:
        a=[]
        for d in (1,0,2):
            q,g,i=go(p,d)
            if q not in names:todo.append(q);names[q]='ASR'[d]+names[p]
            a.append(f'{todo.index(q)}({g},{i})')
        print(todo.index(p),names[p],*(''.join(str(x) for x in y if x<Z) for y in p),*a)
if __name__=='__main__':allstates()
