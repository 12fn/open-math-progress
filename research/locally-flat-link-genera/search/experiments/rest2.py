from smoothzero import *
from smooth3 import band
from movies import replay
results=json.load(open('rest.json'))
for line in open('rest.log'):
 n,g=line.split();g=int(g);d=ds[n]
 L=get(d)
 a=None
 for h,e in [(1,0),(0,1),(2,0)]:
    a=band(R.Link(L),g+L.countComponents()-1,h,e,3)
    if a:break
 if not a and not g:a=smooth(L,1)
 if a:
    try:replay(d,dict(movie=a,top=g))
    except:a=None
 if a:results[n]=a
 print(n,g,a,flush=True)
 json.dump(results,open('rest2.json','w'))
