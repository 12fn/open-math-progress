# event 1, event 19 determinant, relation locations, 3rd harmonic E and k, all with own flow
from hk import *
import sys
def curves():
    out=[]
    for lo,hi,n in ((.02,.469,45),(1.0579,1.0699,25)):
        for j in range(n+1):
            e=L(lo)+(L(hi)-L(lo))*j/n; md=modes(e); u,w=[float(np.arccos(m[0])/(2*pi)) for m in md]
            out.append((float(e),float(h_of_e(e)),u,w))
    return out
if __name__=='__main__':
    c=curves()
    dist=lambda x:abs(x-round(x))
    rel={'4u':lambda u,w:4*u-1,'4w':lambda u,w:4*w-1,'u+w':lambda u,w:u+w-.5,
     '3u-w':lambda u,w:3*u-w,'3u+w':lambda u,w:3*u+w,'3w-u':lambda u,w:3*w-u,'3w+u':lambda u,w:3*w+u,'u-w':lambda u,w:u-w}
    for r in c: print('%.5f %.6f u %.6f w %.6f'%r)
    for n,f in rel.items():
        for a,b in zip(c,c[1:]):
            if a[0]<.5<b[0]:continue
            fa,fb=f(*a[2:]),f(*b[2:])
            for m in range(-2,4):
                if n in('4u','4w','u+w','u-w') and m:continue
                if (fa-m)*(fb-m)<=0: print('REL',n,'=',m,'between e',a[0],b[0],'h',a[1],b[1])
