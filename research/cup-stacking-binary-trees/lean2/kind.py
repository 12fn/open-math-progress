def spec(q,j,d):
 r,b=divmod(240,q)
 x=(j*b+q//2)//q
 return [(r+int(i<x)+d*int(i==0),1) for i in range(j)]+[(r+int(i<b-x)-d*int(i==0),0) for i in range(q-j)]
