"""Verify the transition certificate, using only the arithmetic library in verify.py.
The radius brackets are independently re-checked by verify.checkcase."""
from verify import Q,S,floor,need,sub,coefficients,fbox,checkcase
import json,sys

def bounded(d,c,e,g):
    def upper(i,j):return Q(fbox(i,j)[1],S)
    def lower(i,j):return Q(fbox(i,j)[0],S)
    for i in range(3,d+1):
        need(upper(i,2)+upper(1,2)<lower(i,1),'pendant')
        for j in range(3,d+1):
            need(upper(i,j)<lower(i,2)+lower(j,2),'internal')
        for r in range(1,i+1):
            b=(i-r)*upper(i,1)+r*upper(i,2)
            need(b+(r-2)*c<=(-e if r>=2 else 0),'charge')
    need(d*lower(1,d+1)+lower(2,d+1)+3*lower(2,3)>g,'gain')
    need(c>0 and e>0 and g>0,'positivity')

def large(label,d,bracket,b):
    l,u,t,B=map(Q,bracket)
    need(0<l<=Q(b['x'][0])<Q(b['x'][1])<u<Q(1,2) and t>1,'coarse bounds')
    a=coefficients(False)
    need(a[1:5]==[1,1,2,4],'initial counts')
    def rows(x,y,m):
        # exact small-size prefix gives a common lower bound for every cap >=d
        p=[0,floor(y)]
        for k in range(2,1 if label else m+1):
            p.append(floor(sum(a[n]*x**(k*n) for n in range(1,d+1))))
        result=[0,floor(x)]
        for i in range(2,m+1):
            result.append(sum(result[i-h]*p[h] for h in range(1,min(i,len(p))))//((i-1)*S))
        return result
    need(sum(rows(l,t,d-1))>S and sum(rows(u,1,d-1))>S,'derivative')
    K=42
    den=t if label else t*(1+sum(Q(sub(a,u**h)[2],S) for h in range(2,K+1))+
                              u**(K+1)/(1-u)/(1-4*u**(K+1))**2)
    need(den<B,'denominator')
    # Direct lower bound from 10 degrees and up to 7 cycles.
    r=rows(l,1,10)
    ys=[None,r]
    for h in range(2,1 if label else 8):
        p=[0]+[floor(sum(a[n]*l**(k*h*n) for n in range(1,d+1))) for k in range(1,11)]
        row=[0,floor(l**h)]
        for j in range(2,11):
            row.append(sum(row[j-k]*p[k] for k in range(1,j))//((j-1)*S))
        ys.append(row)
    num=sum((S-fbox(i,j)[1])*r[i-h]*ys[h][j] for i in range(2,11) for j in range(1,11)
             for h in range(1,min(i,len(ys))))
    need(num>B*S**3,'incident score')
    if not label:need(l>=Q(33832,100000) and B<=Q(1218,1000),'Lean inputs')
    print('L' if label else 'U','all caps >=',d,'verified Q <',B,'< H')
if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'threshold.json') as f:data=json.load(f)
    with open('boxes.json') as f:boxes=json.load(f)
    d=data['maxPolynomial']
    need(d==29,'target')
    bounded(d,*[Q(data[k]) for k in ('terminalCharge','gap','positiveGain')])
    print('through cap',d,'verified charges')
    for key in ('LA','UA'):
        checkcase(key,boxes[key])
        large(key=='LA',d+1,data[key],boxes[key])
