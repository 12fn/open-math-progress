from readings import *
def show(s,cls,qs):
    n=len(s)
    for q in qs: rep('q=%d'%q,s,two(cls,q),[1]*n,list(range(1,n+1)))
show((3,1,4,2),[0,0,1,1],[4,5]); show((2,4,5,1,3),[0,1,0,0,1],[5,20,21,22,23,24,25,26,27,28,29,30]); show((2,4,1,5,3),[0,0,1,0,1],[5,10,20])
