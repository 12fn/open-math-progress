from pool import *
D=[1,600,601,1202,2403,3004,3605,4206,4207,4806,4807,4808,5407]
G=10815,D,[],[]
if __name__=='__main__':
 info(G,6)
 for s in range(3,23):
  b=s%3
  R=opt(G,s,b)
  if R:
   print(s,flush=True);pr(G,R)
   tile(G,[(s,b)],6,1000000,echo=True)
