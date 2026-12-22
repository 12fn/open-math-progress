"""Small independent check for 11n_118. Requires no graph generation or libraries."""
from bounds import bracket
from homology import dimension
from verify import require
from itertools import product,combinations
import json
def check(p,coeff,cell):
    require(bracket(p)==[4,coeff],'Jones')
    require(coeff[0]==2 and coeff[-1]==-1,'ends')
    j=4+2*(len(coeff)-1)+1
    require(dimension(p,cell,j)>0 and 2-j+3*cell==4,'vertex count')
    # For v=4 allow all ordinary multiplicities, even zero, on all five pairs.
    t=-16
    mod=1<<64
    target=sum(c*pow(t,i,mod) for i,c in enumerate(reversed(coeff)))*t**4*(1+t)**3%mod
    E=list(combinations(range(4),2))[1:]
    def value(S):
        # Use direct transitive closure.
        a=[[i==j for i in range(4)] for j in range(4)]
        for (i,j),used in zip(E,S):
            if used:a[i][j]=a[j][i]=True
        for r,i,j in product(range(4),repeat=3):
            if a[i][r] and a[r][j]:a[i][j]=True
        k=len(set(map(tuple,a)))
        if a[0][1]:return -t**(5-k)*(1+t)**(2*k-2)
        return t**(4-k)*(1+t)**(2*k-3)
    # Blend the 32 values by the actual absent and present weights, one pair
    # at a time. The last residue represents all multiplicities >=16.
    def test(array):
        if len(array)==1:
            require(array[0]%mod!=target,'congruence survivor')
            return 1
        n=0
        for h in range(17):
            z=16**h%mod
            n+=test([(array[i]*z+array[i+1]*(1-z))%mod for i in range(0,len(array),2)])
        return n
    return test([value(s) for s in product((0,1),repeat=5)])
if __name__=='__main__':
    p=json.load(open('rows.json'))['11n_118'][2]
    c=[2,-2,3,-4,4,-3,2,-1]
    print('assignments excluded',check(p,c,7))
    try:check(p,c,6)
    except ValueError as e:print('rejected false cell',e)
    else:raise ValueError('missed corruption')
