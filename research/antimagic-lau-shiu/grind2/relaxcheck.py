"""Verify the Section 8 integer vector without using its target calculations."""
def verify(a,b,m,rows):
    def need(ok):
        if not ok:raise ValueError('invalid vector')
    need(len(rows)==a*b)
    values=[]
    colors=set()
    for i in range(a):
        totals=[0]*m
        ends=[]
        for row in rows[i*b:i*b+b]:
            need(len(row)==2*m+1 and all(type(w) is int for w in row))
            values.extend(row)
            u,v=row[0],row[0]
            for j in range(m):
                l,r=row[2*j+1:2*j+3]
                u+=l
                v+=r
                totals[j]+=l+r
            ends.append((u,v))
        need(len(set(totals))==1)
        for u,v in ends:
            need(len({u,v,totals[0]})==3)
            colors.update((u,v,totals[0]))
    need(len(colors)==3)
    surplus=0
    for i,x in enumerate(sorted(values),1):
        surplus+=x-i
        need(surplus>=0)
    need(surplus==0)

def run():
    from relaxation import rows
    count=0
    for a in range(2,17,2):
        for b in range(3,26,2):
            for m in range(b+2,4*b,2):
                if 3*m+4<4*b or (a==2 and m==4*b-1):continue
                d=m-b
                while d%2==0:d//=2
                if (a*d)%(m-b):continue
                verify(a,b,m,list(rows(a,b,m)))
                count+=1
    print('Verified',count,'integer vectors for odd-m candidates in the small sweep.')
    count=0
    for a in range(4,111,2):
        for b in range(3,17,2):
            m=4*b-1
            if a%((m-b)&-(m-b)):continue
            verify(a,b,m,list(rows(a,b,m)))
            count+=1
    print('Verified',count,'boundary vectors for b < 17 and a <= 110.')
    v=list(rows(4,3,7))
    v[0][0]+=1
    try:verify(4,3,7,v)
    except ValueError:pass
    else:raise RuntimeError("accepted a mutation")
    # Constant additions on a 4-cycle preserve all vertex sums, but here
    # make an edge negative so the first prefix inequality fails.
    v=list(rows(4,3,7))
    for i in range(2):
        v[i][1]+=10000*(-1)**i
        v[i][3]-=10000*(-1)**i
    try:verify(4,3,7,v)
    except ValueError:pass
    else:raise RuntimeError("accepted a bad prefix")

if __name__=='__main__':run()
