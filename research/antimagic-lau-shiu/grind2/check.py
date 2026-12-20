"""Independent verification on the graph. No solver or construction imports."""
def check(a,b,m,rows,k):
    def require(p,msg):
        if not p:raise ValueError(msg)
    require(all(type(x) is int and x>0 for x in (a,b,m,k)), 'parameters')
    rows=list(rows)
    require(len(rows)==a*b,'row count')
    lab=[]
    for c in range(a):
        for i in range(b):
            L=rows[c*b+i]
            require(len(L)==1+2*m,'width')
            u=(c,2*i)
            v=(c,2*i+1)
            lab.append((u,v,L[0]))
            for j in range(m):
                x=(c,2*b+j)
                lab.append((u,x,L[2*j+1]))
                lab.append((v,x,L[2*j+2]))
    seen=set()
    sums={}
    for u,v,f in lab:
        require(type(f) is int and 1<=f<=len(lab) and f not in seen,'bijection')
        seen.add(f)
        for w in (u,v):sums[w]=sums.get(w,0)+f
    for u,v,_ in lab:
        require(sums[u]!=sums[v],'adjacency')
    colors=sorted(set(sums.values()))
    require(len(colors)==k,('color count',len(colors)))
    return colors

if __name__=='__main__':
    import sys,json,argparse
    parser=argparse.ArgumentParser(description="Verify [a,b,m,rows] records from standard input.")
    parser.add_argument('colors',type=int)
    opt=parser.parse_args()
    ct=0
    for line in sys.stdin:
        a,b,m,rows=json.loads(line)
        print(a,b,m,check(a,b,m,rows,opt.colors))
        ct+=1
    if not ct:parser.error('no records')
