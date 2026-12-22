"""Optional resolution check near land freezing. Output is not a completeness test."""
from search import shoot
def scan(sign):
    left=-1+sign*.1
    f=shoot(left)[0]
    for i in range(1,2401):
        right=-1+sign*.1/(1+i/400)**2
        g=shoot(right)[0]
        if g*f<0:
            l,r=left,right
            for _ in range(38):
                s=(l+r)/2
                if shoot(s)[0]*g>0:r=s
                else:l=s
            residual,E=shoot(s)
            if abs(residual)<1.e-5:yield s,E
        left,f=right,g

if __name__=='__main__':
    for sign in [-1,1]:
        for t,E in scan(sign):print(t,*E,flush=True)
