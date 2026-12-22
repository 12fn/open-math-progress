from crit import *
import sys
for k,f in((4,'classes4.txt'),(5,'classes5.txt')):
    S=Sys(k);bad=0
    for l in open(sys.argv[1]+'/'+f):
        c,_,t=l.split();m={v:t[2*i] for i,v in enumerate(S.V)}
        for C,E in S.comps(S.code(c)):
            for v in C: bad+=(m[v]=='.')!=(not E)
    print(k,'dots exactly at loopless singletons:',bad==0)
# Li's lift and k<=6: every window of the lift lies in the rotation class
for k in range(1,7):
    for p in itertools.permutations(range(1,k+1)):
        for m in(1,2,3):
            h=[m*(x-1)+a for a in range(1,m+1) for x in p]; assert sorted(h)==list(range(1,m*k+1))
            assert windows(h,k)<={p[i:]+p[:i] for i in range(k)}
print('Li Prop 7.2 lift checked, k<=6, m<=3')
