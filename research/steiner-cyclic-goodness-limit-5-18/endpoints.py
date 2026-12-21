"""Rows (x,y,L) give L pairs x+j, y-j, indexed from j=0."""
def scheme(a,b):
    return [
        ([(a+1,3*a-1,a-1),(5*a+1,7*a-2,a-1),
          (2,4*a-1,a-1),(4*a,8*a,a+1)],
         [(1,2*a),(3*a,7*a-1)]),
        ([(a+2,3*a,a-1),(5*a+3,7*a+2,a),
          (1,4*a,a),(4*a+2,8*a+2,a)],
         [(a+1,5*a+2),(2*a+1,4*a+1)]),
        ([(a+3,3*a+2,a),(5*a+4,7*a+4,a),
          (1,4*a+3,a+1),(4*a+4,8*a+3,a-1)],
         [(a+2,5*a+3),(6*a+4,8*a+5)]),
        ([(a+2,3*a+3,a+1),(5*a+5,7*a+5,a),
          (1,4*a+3,a),(4*a+4,8*a+5,a)],
         [(a+1,5*a+4),(6*a+5,8*a+7)]),
    ][b]

def positions(s):
    if s==1:return [(1,2)]
    if s==2:return [(1,2),(3,5)]
    if s==3:return [(2,3),(1,4),(5,7)]
    runs,extra=scheme(*divmod(s,4))
    return extra + [(x+j,y-j) for x,y,L in runs for j in range(L)]
