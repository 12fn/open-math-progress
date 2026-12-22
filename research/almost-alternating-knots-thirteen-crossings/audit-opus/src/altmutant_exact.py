import json,subprocess
D=json.load(open('own_rows.json'))
def F(vec,a,z,M=2**64):
    vec=json.loads(vec)
    ia=pow(a,-1,M);iz=pow(z,-1,M);p=lambda b,i,e:pow(b if e>=0 else i,abs(e),M);t=0
    for n,row in enumerate(vec[2:],vec[0]):
        for i,c in enumerate(row[2:]):t+=c*p(a,ia,row[0]+i)*p(z,iz,n)
    return t%M
# exact closing of the K' alternating case: F(3^{+-1},5) mod 2^64 of every graph row against every prime alternating knot through 13
i3=pow(3,-1,2**64);S=lambda k:frozenset((F(D[k]['kauffman_polynomial_vector'],3,5),F(D[k]['kauffman_polynomial_vector'],i3,5)))
N=[l.rstrip('\n').split('\t') for l in list(open('../../results.tsv'))[1:]];G=[r[0] for r in N if r[3]=='no']
miss=[k for k in D if int(D[k]['crossing_number'])>2 and not D[k]['kauffman_polynomial_vector']]
A={}
for k,v in D.items():
    if v['alternating']=='Y' and int(v['crossing_number'])>2:
        for x in S(k):A.setdefault(x,[]).append(k)
print('missing vectors',miss,'alternating knots',len({y for x in A.values() for y in x}),'negatives',len(G),'coincidences',[(k,A[x]) for k in G for x in S(k) if x in A])
