from schur_search import colourable, P
# Schur-type: l=1 atleast == generalized Schur S2(k)=k^2+k-1
for k in range(2,7):
    n=k*k+k-1
    a=colourable(1,k,n-1,'atleast')[0]; b=colourable(1,k,n,'atleast')[0]
    print('S2(k)',k,a,b)
# l=2 exact: k^2+2k for k>=3 ; S2(2;2)?
for k in range(2,9):
    n=P(2,k)
    print('l=2',k,n,colourable(2,k,n-1,'exact')[0],colourable(2,k,n,'exact')[0],colourable(2,k,n,'atleast')[0])
