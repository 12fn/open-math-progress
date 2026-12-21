"""Serialize the parenthesized witnesses for the kernel.
Enumeration order here is checked for equality to an independent Lean list.
"""
def parse(s, host):
    tokens = iter(s)
    labels = iter(range(18))
    def read():
        a = next(tokens)
        if a == '(':
            l,r = read(),read()
            assert next(tokens) == ')'
            return (l,r)
        return next(labels) if host else ord(a)-97
    assert next(tokens)=='('
    t=read(), read(), read()
    assert next(tokens)==')' and next(tokens,None) is None
    return t

def size(t):
    return 1 if type(t)==int else sum(map(size,t))
def key(t):
    return '0' if type(t)==int else '1'+''.join(map(key,t))
def norm(t):
    if type(t)==int:
        return t
    return tuple(sorted(map(norm,t),key=lambda r:(size(r),key(r))))
def order(t):
    return [t] if type(t)==int else sum(map(order,t),[])
def emit(t,names):
    if type(t)==int:
        return f'(l {names[t]})'
    return '(f '+emit(t[0],names)+' '+emit(t[1],names)+')'

def pair(line):
    h,w=line.split()
    a,b,c=parse(h,True)
    u,v,z=parse(w,False)
    if size(c)==9:
        a,b=norm(((a,b),c))
        h=(a,b)
        typ=(0,9,9)
    else:
        a,b,c=norm((a,b,c))
        typ=tuple(map(size,(a,b,c)))
        h=(a,(b,c))
    names={x:i for i,x in enumerate(order(h))}
    return (typ,key(h)),emit(h,names),emit((u,(v,z)),names)

def cat(xs,combine):
    if len(xs)==1:
        return xs[0]
    n=len(xs)//2
    return combine(cat(xs[:n],combine),cat(xs[n:],combine))

def group(f,k,labels):
    a=cat(labels,lambda x,y:f'({x} ++ {y})')
    b=cat(['ok_'+l for l in labels],lambda x,y:f'(Six.append {x} {y})')
    print(f'def {k} := {a}\ntheorem ok_{k} : Found {k} := {b}', file=f)

def export():
    rows=sorted(map(pair,open('../pairs18.txt')))
    assert len(rows)==2410 and len({k for k,_,_ in rows})==len(rows)
    files=[]
    for start in range(0,len(rows),20):
        name=f'Cert{start//20:03}'
        files.append(name)
        with open(name+'.lean','w') as f:
            print('import Verify\nnamespace Six\nopen Tree\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192',file=f)
            labels=[]
            for offset in range(start,min(start+20,len(rows)),4):
                label=f'part{offset}'
                labels.append(label)
                hs=',\n'.join(h for _,h,u in rows[offset:offset+4])
                us=',\n'.join(u for _,h,u in rows[offset:offset+4])
                print(f'def {label} := [\n{hs}]\ntheorem ok_{label} : Found {label} :=\n  batch [\n{us}] (by decide +kernel)',file=f)
            group(f,name.lower(),labels)
            print('end Six',file=f)
    with open('All.lean','w') as f:
        for name in files:
            print('import '+name,file=f)
        print('namespace Six',file=f)
        group(f,'submitted',[name.lower() for name in files])
        print('end Six',file=f)
if __name__=='__main__':
    export()
