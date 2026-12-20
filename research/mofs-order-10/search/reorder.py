from itertools import permutations,product
Y=[602705,608643,345641,658533,122982,574680,102164,563754,807220,796294,412242,334028,305329,300355,201906,184965,139528]
P=[p for p in permutations(range(5)) if all((p[i]+p[-i])%5==0 for i in range(5))]
for p,q,r in product(P,P,permutations(range(5))):
 s=(*p,*(5+i for i in r),*(10+(-r[-i])%5 for i in range(5)),*(15+i for i in q))
 Z=[sum((x>>j&1)<<i for i,j in enumerate(s)) for x in Y]
 L=[sum(i*(x>>i&1)*(-1 if i//5 in (1,2) else 1) for i in range(20))%5 for x in Z[:8]]
 if (2*L[0]+L[2])%5==0 and (2*L[4]+L[6])%5==0:
  print(','.join(map(str,Z)));break
