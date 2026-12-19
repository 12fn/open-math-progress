"""Standalone proof verifier. Python 3 standard library. No solver, no generator imports."""
from itertools import product
from pathlib import Path
import json
import sys

class Invalid(ValueError):pass

def require(condition):
    if not condition: raise Invalid("failed proof obligation")

def tree(l,k,data):
    n=k*k+((l+1)*(l-2)//2+2)*k+l*(l-2)
    def visit(node,colour):
        require(type(node)==list and node and type(node[0])==int)
        code=node[0]
        if code==2:
            require(len(node)==4)
            x=node[1]
            require(type(x)==int and 1<=x<=n and x not in colour)
            visit(node[2],{**colour,x:0})
            visit(node[3],{**colour,x:1})
        else:
            require(code in (0,1) and len(node) in (k+1,k+2))
            xs=node[1:k+1]
            for x in xs:
                require(type(x)==int and 1<=x<=n and colour.get(x)==code)
            require(len(set(xs))==l)
            target=sum(xs)
            require(target<=n)
            if len(node)==k+1:
                require(colour.get(target)==code)
            else:
                require(target not in colour)
                visit(node[-1],{**colour,target:1-code})
    visit(data,{1:0})

def polynomial(data):
    # Degree <=4 per variable. Integer evaluations at five values per variable
    # uniquely determine such a polynomial. Work directly with the inequalities.
    anchors={(s,7-s,1) for s in range(1,7)}|{(2,1,4),(2,2,4),(1,3,4)}
    # Two additional expansions verify the sign shortcut used in the paper.
    base={(1,2,1):[(-26,-9,-13),(-22,-15,0),(-20,-4,-2)],
          (2,1,1):[(-20,-5,0)]}
    # Triples transcribed from the paper-proof table.
    printed={
        (1,6,1):[(2,71,43),(142,65,97),(4,384,14)],
        (2,5,1):[(27,71,49),(110,61,93),(326,455,181)],
        (3,4,1):[(46,71,55),(78,57,89),(552,514,336)],
        (4,3,1):[(59,71,61),(46,53,85),(682,561,479)],
        (5,2,1):[(66,71,67),(14,49,81),(716,596,610)],
        (6,1,1):[(88,75,0)],
        (1,3,4):[(35,17,19),(34,5,37),(418,249,239)],
        (2,2,4):[(30,17,25),(2,1,33),(380,224,310)],
        (2,1,4):[(16,4,0)]}
    anchors.update(base)
    def f(a):return ','.join(map(str,a))
    require(set(data)==set(map(f,anchors)))
    for a in anchors:
        row=data[f(a)]
        for col,terms in enumerate(row):
            positions=[]
            for t in terms:
                require(len(t)==4 and all(type(n)==int for n in t))
                require(all(0<=d<=4 for d in t[:3]) and t[3]!=0)
                positions.append(tuple(t[:3]))
            require(len(positions)==len(set(positions)))
            neg={pos:t[3] for pos,t in zip(positions,terms) if t[3]<0}
            if a in base:
                values=base[a][col]
                require(neg=={p:c for p,c in zip([(0,0,0),(1,0,0),(0,1,0)],values) if c})
            else:
                require(not neg)
                d=dict(zip(positions,[t[-1] for t in terms]))
                require(tuple(d.get(e,0) for e in [(0,0,0),(1,0,0),(0,1,0)])==printed[a][col])
        for x,y,z in product(range(5),repeat=3):
            s=a[0]+x
            j=1 if a[1]==1 else a[1]+y
            l=s+j
            m=a[2]+z
            k=l+m
            n=k*k+((l+1)*(l-2)//2+2)*k+l*(l-2)
            c=l*(l-1)//2
            d=k*(1+s)+c-1
            b=sum(range(l,l+s))+m*l
            if j==1:
                expected=[2*(n-2*d-b-2*l-1)]
            else:
                low=n-2*d+1
                v=low-b+j*(j-1)//2
                h=j-1
                expected=[2*v-j*(2*(l+s+1)+4*(h+l-2)+5+h),
                          2*(low-2*k*l-c),
                          2*((k-j)*v-j*(k*j+c-j*(j-1)//2+b))]
            values=[sum(co*x**i*y**r*z**t for i,r,t,co in terms) for terms in row]
            require(values==expected)

def starts(lines):
    # Direct minimization using the colour-block sums, independent of the
    # polynomial-root algorithm in threshold.py.
    require(len(lines)==98)
    for l,line in enumerate(lines,3):
        label,k=map(int,line.split())
        require(label==l and k>=l)
        def qualifies(x):
            if x==l and l>=5:return False
            n=x*x+((l+1)*(l-2)//2+2)*x+l*(l-2)
            for s in range(1,l):
                t=sum(range(s+1,s+l+1))+(x-l)*(s+1)
                y=sum(range(1,s+1))+sum(range(t,t+l-s))+x-l
                if y>n:return False
            return True
        require(qualifies(k) and all(not qualifies(x) for x in range(l,k)))

def check(folder):
    starts((folder/'starts.txt').read_text().splitlines())
    for l in (3,4,5,6):
        for k in range(l if l<=4 else l+1,l+4):
            tree(l,k,json.loads((folder/f"{l}-{k}.json").read_text()))
    polynomial(json.loads((folder/"polynomials.json").read_text()))

if __name__=="__main__":
    check(Path(sys.argv[1] if len(sys.argv)>1 else "cert"))
    print("Verified all 14 exact upper bounds and the polynomial identities. Verified K(3) through K(100).")
