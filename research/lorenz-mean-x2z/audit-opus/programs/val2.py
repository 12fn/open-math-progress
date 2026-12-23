import val; from val import *
val.DESC=0; val.CHECKPOS=True
u,e=start(); 
while e<0.1693: e=min(e+0.01,0.1693); u=solve(u,e)
hi='169359/1000000'
u=box('16935/100000',hi,u); print('fails for r>=',1+1/Fr(hi)**2,float(1+1/Fr(hi)**2))
val.CHECKPOS=False; box('0.16936','0.16937',u); box('0.169374','0.169376',u)
print(1+1/.16936**2,1+1/.16937**2)
