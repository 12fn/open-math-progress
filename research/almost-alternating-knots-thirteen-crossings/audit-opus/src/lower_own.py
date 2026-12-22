import json,collections,regina as R
from own_moves import *
D=json.load(open('own_rows.json'));N={l.split('\t')[0]:l.rstrip('\n').split('\t') for l in list(open("../../results.tsv"))[1:]}
kh=lambda k:[tuple(x) for x in json.loads(D[k]['khovanov_unreduced_integral_vector'])]
def jon(k):
    j=R.Link.fromPD(json.loads(D[k]['pd_notation'])).jones();return j.minExp(),j.maxExp(),int(str(j[j.minExp()])),int(str(j[j.maxExp()]))
J={k for k in N if min(map(abs,jon(k)[2:]))>1}
print('both ends nonunit',len(J),'= rows labelled Jones',J=={k for k in N if N[k][6]=='Jones'},collections.Counter(int(D[k]['crossing_number']) for k in J))
W={k for k in N if len({2*i-j for t,r,i,j in kh(k) if t==0 and r})>=4}
print('rational Kh on >=4 diagonals',sorted(W),'labelled',sorted(k for k in N if N[k][6]=='width'))
X=[]
for k in N:
    a,b,ca,cb=jon(k);free=[(i,j) for t,r,i,j in kh(k) if t==0 and r]
    if len(free) and -a-1 in [j for i,j in free] and a-1 not in [j for i,j in free]:free=[(-i,-j) for i,j in free]
    lo=[i for i,j in free if j==a-1];hi=[i for i,j in free if j==b+1]
    # a side survives only with a unit coefficient and a single homological degree at that quantum degree
    s=(abs(ca)==1 and len(set(lo))==1)+(abs(cb)==1 and len(set(hi))==1)
    if s==0 and k not in J:X.append(k)
print('no side possible (unit end and one Kh cell), not Jones:',sorted(X),'labelled extremal',sorted(k for k in N if N[k][6]=='extremal'))
