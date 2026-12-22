from search import shoot,search
def sweep():
    yield from ((t,E) for t,E in search() if abs(t+1)>.1)
    for sign in [-1,1]:
        last=-1+sign*.1
        f=shoot(last)[0]
        for i in range(1,451):
            t=-1+sign*.1/(1+i/50)**2
            g=shoot(t)[0]
            if g*f<0:
                l,r=last,t
                for _ in range(40):
                    s=(l+r)/2
                    if shoot(s)[0]*g>0:r=s
                    else:l=s
                res,E=shoot(s)
                if abs(res)<1.e-5:yield s,E
            last,f=t,g
if __name__=='__main__':
    for t,E in sorted(sweep()):print(t,*E)
