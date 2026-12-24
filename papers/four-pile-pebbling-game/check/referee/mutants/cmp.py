# Compare the verdict of the verifier with the game itself, mutant by mutant.
v={tuple(map(int,l.split()[:2])):int(l.split()[2]) for l in open('verifier.log')}
d={tuple(map(int,l.split()[:2])):int(l.split()[2]) for l in open('game.log')}
S=dict((x[0],x[1:]) for x in map(eval,open('sites.txt')))
print(len(v),len(d)); from collections import Counter
print(Counter((v[x]>0,d[x]>0) for x in v if x[0]>=0),'(verifier rejects, game differs for k<=17)')
print('verifier code',Counter(v.values()))
for x in v:
    if (v[x]>0)!=(d[x]>0): print('DISAGREE',x,S.get(x[0]),v[x],d[x])
