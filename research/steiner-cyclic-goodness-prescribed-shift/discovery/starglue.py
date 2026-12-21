from star import *
def attempt(p,s):
 g=[(p,p%3),(s,s%3)]
 for i in range(500):
  L=[opt(G,k,b,weights=lambda a:random.random()) for k,b in g]
  if not all(L):break
  if not all(tile(G,[goal],6,150000,[R]) for R,goal in zip(L,g)):continue
  print(p,s,i,flush=True)
  for width in [3,6,12]:
   Z=flex(G,g,6,1500000,L,echo=True,radius=width)
   if Z:
    print('SUCCESS',flush=True);store('z15',[],Z);return
if __name__=='__main__':attempt(*map(int,sys.argv[1:]))
