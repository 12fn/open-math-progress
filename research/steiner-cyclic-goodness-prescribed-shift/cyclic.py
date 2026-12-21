"""Full shift rows in the two exceptional classes, before endpoint rows."""
def data(r,h,t,n):
    if r==15:
        return (t+2,3*t+3,[0,n+h,3*n+1+h,2*t],
                [(t,6*t+6),(t+2,4*t+2),(3*n+2+2*h,5*t+3),
                 (5*n+3+2*h,3*t+2),(3*t+4,4*t+3)])
    if h:
        return (t+1,3*t+2,[0,n+1],
                [(2*n+2,8*n+5),(3*n+3,11*n+8)])
    return (t+1,3*t+1,[0,n-1,t-2,3*n,3*n+2,2*t],
            [(t,11*n+3),(3*n,5*t+1),(2*t-1,4*t+3),
             (5*n+1,5*n+3),(3*t+2,4*t+2),(3*t+5,4*t-2)])

def middle(r,t):
    n,h=divmod(t,2)
    X,Y,J,R=data(r,h,t,n)
    for j in range(2*t+1):
        if j not in J:
            x=X+j
            y=Y+3*t-j-(j+t)%(2*t+1)
            R.append((x,y))
    return R

small={
    45:[(1,19),(2,11),(3,18),(4,10),(5,7),(6,16),(8,9)],
    51:[(1,19),(2,23),(3,21),(4,12),(5,10),(6,8),(7,11),(9,13)],
    81:[(1,39),(2,34),(3,32),(4,33),(5,19),(6,17),(7,21),
        (8,18),(9,20),(10,12),(11,14),(13,30),(15,16)]
}
def rows(v):
    import sys
    sys.path[:0]=['base','base/base']
    from endpoints import positions
    from formulas import near
    sys.path.insert(0,".")
    if v in small:return small[v]
    t,r=divmod(v,18)
    assert r in (9,15) and t>=2
    N=v//2-2*t
    return middle(r,t)+[(b-a,N+a) for a,b in (positions if r==9 and t%2 else near)(t)]
