import json,sys
S={}
for q in sys.argv[1:]:
 for line in open(q):
    b,m,D,tw,*L=map(int,line.split())
    S[b,m,D,tw]=L
for z,L in sorted(S.items()):
    b,m,D,tw=z;p=b*(2*m+1)
    if (b,m,D,1-tw) in S:
        print(json.dumps([*z,[L[:p],L[p:]]],separators=(',',':')))
