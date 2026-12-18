# (untrusted) writes asym.json: data for the asymptotic step (verified by `checker.py asym`)
import json
from asym_proto import build
nom=json.load(open('asym_nom_16.json'))
UW={'0':((0,-1,1,0,0,0),(0,0,-1,0,0,1)),'1':((-1,1,0,0),(0,-1,0,1)),'2':((-1,0,1,0),(0,0,-1,1)),'3':((0,0,-1,0,1,0),(0,0,-1,1,0,0))}
out={'eps':'1/5000','V':1000,'N':20,'cases':{}}
for r in '0123':
    c=nom[r]; E,A,B,C,R=build(c['par'],c['d'],c['m'],c['x'])
    out['cases'][r]={'par':c['par'],'d':c['d'],'m':c['m'],'theta16':c['theta'],'u':list(UW[r][0]),'w':list(UW[r][1]),
                     'R':[[str(v) for v in row] for row in R]}
json.dump(out,open('asym.json','w'))
print('written', {r:(len(out['cases'][r]['R']),len(out['cases'][r]['R'][0])) for r in '0123'})
