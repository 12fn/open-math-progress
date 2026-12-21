"""Middle distance certificates. An entry x,y means x,y,min(x+y,v-x-y)."""
def cases(t,n):
    # key -> (s, gap, rotation, type, skipped indices, new pairs, goodness)
    return {
        '1':(t-1,-2,1,'C',[t-1, t, 2*t],
             [(t,5*t-1),(t+1,6*t),(4*t-1,7*t)],5*t),
        '3':(t,-2,1,'A',[2*t],[],5*t+1),
        '7':(t,0,0,'B',[],[],5*t+3),
        '9e':(t,-2,1,'A',[n-2,n,2*n,3*n,4*n-2,4*n],
              [(3*n-1,11*n+2),(3*n+1,10*n),(4*n+1,8*n),
               (5*n+1,6*n-1),(6*n+4,8*n-1),(8*n+3,14*n+2)],5*t+1),
        '9o':(t,0,0,'A',[0,n+1],[(2*n+2,8*n+5),(3*n+3,11*n+8)],5*t+2),
        '13e':(t,0,0,'A',[n],[(3*n+1,11*n+3),(8*n+2,14*n+5)],5*t+3),
        '13o':(t,1,0,'A',[n],[(3*n+2,11*n+10),(6*n+5,8*n+8)],5*t+4),
        '15e':(t,0,0,'B',[0,n,n+1,3*n+1],
               [(2*n+1,12*n+3),(3*n+1,7*n+2),(3*n+2,9*n+2),
                (5*n+2,9*n+3),(8*n+2,14*n+6)],5*t+3),
        '15o':(t,0,0,'B',[0,n+1,3*n+2,3*n+3],
               [(2*n+2,12*n+9),(3*n+3,7*n+5),(5*n+4,7*n+6),
                (5*n+5,9*n+7),(8*n+6,14*n+13)],5*t+3),
    }
small={
  2:[(5,9),(3,8),(6,7),(10,17),(4,12)],
  4:[(5,19),(6,15),(7,23),(11,14),(8,20),(10,12),(9,17),(13,16),(18,31)]
}

def middle(t,r):
    v=18*t+r
    key=str(r)+('eo'[t%2] if r>=9 else '')
    s,g,e,typ,J,L,k=cases(t,t//2)[key]
    if key=='9e' and t in small:
        return s,k,small[t]
    pairs=[]
    for j in range(2*t+1):
        if j in J:continue
        l=(j+t+e)%(2*t+1)
        u=3*t-j-l if typ=='A' else l
        pairs.append((s+1+(3*t-j-l if typ=='C' else j),s+2*t+2+g+u))
    return s,k,pairs+L
