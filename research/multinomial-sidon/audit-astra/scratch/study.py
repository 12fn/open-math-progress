from enumerate import rows
from collections import Counter
import sys
for n in map(int,sys.argv[1:]):
 v,edges=rows(n)
 print('rank    value      live #end #start  max span end  max span start   max top triple width')
 for i in range(0,len(v),10):
    e=[t for t in edges if i<=t[-1]<i+10]
    s=[t for t in edges if i<=t[0]<i+10]
    live={x for t in edges if t[0]<i for x in t if x>=i}
    print('%4i %12.4g %5i %5i %5i    %3i      %3i      %3i'%(i,v[i],len(live),len(e),len(s),max([0]+[t[-1]-t[0] for t in e]),max([0]+[t[-1]-t[0] for t in s]),max([0]+[t[-1]-t[1] for t in e])))
