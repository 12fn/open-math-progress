import json,collections
D=json.load(open('own_rows.json'));N=[l.rstrip('\n').split('\t') for l in list(open('../../results.tsv'))[1:]]
G=[r[0] for r in N if r[6]=='graph'];C=collections.Counter();thin=[]
for k in G:
    K=json.loads(D[k]['khovanov_unreduced_integral_vector']);n=len({2*i-j for t,r,i,j in K if t==0 and r});C[n]+=1
    if n<3:thin.append(k)
print('rational diagonals over the 256 graph rows',dict(C),'thin',thin)
