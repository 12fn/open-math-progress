import sys,json
for line in sys.stdin:
    a,b,m,*labels=map(int,line.split())
    n=b*(2*m+1)
    rows=[]
    for i in range(a):
        z=labels[i*n:(i+1)*n]
        for j in range(b):
            row=[z[j]]
            for k in range(m):
                row+=[z[b+j*m+k],z[b+b*m+j*m+k]]
            rows.append(row)
    print(json.dumps([a,b,m,rows],separators=(',',':')))
