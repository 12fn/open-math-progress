from gen import *
import gen
random.seed(3);f=F
def rectgrid(k,ls,hs,eps=1):
    """same-hand grid: Q rectangles with widths ls[i], heights hs[j]"""
    k=F(k);n=len(ls);m=len(hs);faces=[];kind=[];C={}
    # rect (i,j) lower-left corner: moving right past a vertical pleat between (i,j),(i+1,j): +l_i+1 , and shift y by -k ; up: +h_j+1, shift x +k
    for i in range(n):
        for j in range(m):
            C[i,j]=(sum(map(F,ls[:i]),F(0))+i+k*j, sum(map(F,hs[:j]),F(0))+j-k*i)
    q=lambda i,j:[(C[i,j][0]+a*F(ls[i]),C[i,j][1]+b*F(hs[j])) for a,b in ((0,0),(1,0),(1,1),(0,1))]
    for i in range(n):
        for j in range(m): faces.append(q(i,j));kind.append('Q')
    for i in range(n-1):
        for j in range(m): A,B=q(i,j),q(i+1,j);faces.append([A[1],B[0],B[3],A[2]]);kind.append('P')
    for i in range(n):
        for j in range(m-1): A,B=q(i,j),q(i,j+1);faces.append([A[3],A[2],B[1],B[0]]);kind.append('P')
    for i in range(n-1):
        for j in range(m-1): faces.append([q(i,j)[2],q(i+1,j)[3],q(i+1,j+1)[0],q(i,j+1)[1]]);kind.append('D')
    return faces,kind,1
if __name__=='__main__':
  for k in (1,f(3,2),2,3):
    for ls,hs in (((1,1),(1,1)),((5,f(1,5)),(5,f(1,5))),((f(1,5),5),(5,f(1,5))),((9,f(1,5),9),(9,9)),((9,f(1,5),9),(9,9,9)),((9,f(1,2),9),(9,f(1,2),9)),((9,1,9),(9,9)),((9,1,9),(9,9,9)),((9,f(9,10),9),(9,9)),((3,2,3),(3,4,3)),((9,1,1,9),(9,9))):
        m=Gen(*rectgrid(k,ls,hs));S=m.solver();nb=len(m.pl)
        ws=list(product((0,1),repeat=nb)) if nb<=12 else [[random.randint(0,1) for _ in range(nb)] for _ in range(4000)]
        c=sum(S.solve(m.assum(dict(zip(m.pl,w)))) for w in ws)
        print('k',k,'widths',[str(x) for x in ls],'heights',[str(x) for x in hs],'folds',c,'/',len(ws),flush=True)
