"""Examples with both parallelograms and trapezoids, as in mixed.md."""
from collections import defaultdict
from fractions import Fraction as F
from exact import Arrangement,add,rot
from arrays import quad


def mixed(rows,k=1,extra=0):
    k=F(k)
    a,b=(k+1)/2,(1-k)/2
    n,m=len(rows[0]),len(rows)
    eps={(i,j):1 if c=='+' else -1 for j,row in enumerate(rows)
         for i,c in enumerate(row)}
    def coordinate(size,height,step):
        out={}
        gap=0
        for i in range(size):
            offsets=[0]
            for j in range(height-1):
                offsets.append(offsets[-1]+step(i,j))
            if i:
                gap=max(out[i-1,j]-offsets[j] for j in range(height))+k+2+extra
            for j in range(height):
                out[i,j]=gap+offsets[j]
        return out
    xs=coordinate(n,m,lambda i,j:k*(eps[i,j]+eps[i,j+1])/2)
    ys=coordinate(m,n,lambda j,i:-k*(eps[i,j]+eps[i+1,j])/2)
    boundary=[(min(t.values())-k-3,max(t.values())+k+3) for t in (xs,ys)]
    pts=defaultdict(list)
    ends=defaultdict(list)
    for (i,j),sign in eps.items():
        p,v=(a,b),(1,0)
        def orient(p):
            return (sign*p[0],p[1])
        for _ in range(4):
            def link(u):
                x,y=orient(u)
                return ('H' if x else 'V',i-int(x<0),j-int(y<0))
            x,y=orient(add(v,rot(v)))
            q=('Q',i-int(x<0),j-int(y<0))
            d=('D',i,j)
            corner=add((xs[i,j],ys[j,i]),orient(p))
            for f in (q,d,link(v),link(rot(v))):
                pts[f].append(corner)
            ends[link(v)].append((q,d))
            p,v=rot(p),rot(v)
    for (kind,i,j),points in list(pts.items()):
        for ax,idx,size in ((0,i,n),(1,j,m)):
            if kind in ('Q','HV'[ax]) and idx in (-1,size-1):
                bound=boundary[ax][idx!=-1]
                points.extend([(bound,y) if ax==0 else (x,bound) for x,y in points])
    faces={f:quad(ps) for f,ps in pts.items()}
    polarity={}
    for e,bevels in ends.items():
        h,i,j=e
        q0=bevels[0][0]
        for q in [('Q',i,j),('Q',i-int(h=='V'),j-int(h=='H'))]:
            polarity[q,e]=-1 if q==q0 else 1
        for q,d in bevels:
            polarity[d,e]=polarity[q,e]
    arr=Arrangement(faces,('D',0,0),lambda q,p:(p,polarity[q,p]))
    def order(cell,signs):
        if not signs:
            return list(cell)
        adjacent={e:{q for q in cell if (q,e) in polarity} for e in signs}
        secondary={}
        for e in signs:
            for q,d in ends[e]:
                if q in cell and d in cell:
                    f,=[f for f in signs if f!=e and {q,d}<=adjacent[f]]
                    secondary[f]=e
        def attach(stack,q,e,branch):
            if signs[e]*polarity[q,e]==1:
                return stack+[e]+branch
            return branch+[e]+stack
        def group(e,side):
            group_faces={q for q in adjacent[e] if polarity[q,e]==side}
            if len(group_faces)==1:
                return list(group_faces)
            root,=[q for q in group_faces if q[0]=='Q']
            ans=[root]
            for f in sorted(secondary):
                if secondary[f]==e and root in adjacent[f]:
                    d,=adjacent[f]-{root}
                    ans=attach(ans,root,f,[d])
            return ans
        main=sorted(set(signs)-secondary.keys())
        if len(main)==1:
            e,=main
            return group(e,signs[e])+[e]+group(e,-signs[e])
        a0,b0=main
        root,=adjacent[a0]&adjacent[b0]
        ans=[root]
        for e in main:
            ans=attach(ans,root,e,group(e,-polarity[root,e]))
        return ans
    return arr,order
