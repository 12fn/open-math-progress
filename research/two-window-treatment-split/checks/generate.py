"""Construct candidate piecewise polynomial solutions. Independent verification in verify.py."""
from fractions import Fraction as Q
import json
import sys

SCALE = 10**36
DEGREE = 26
M = 8

def solve(x):
    initial = [SCALE, SCALE, 0, 0]
    rows = []
    for d, sign in [(x,1),(0,0),(1-x,-1)]:
        for j in range(M):
            h = Q(1,2*M)
            p = [[z] for z in initial]
            for k in range(DEGREE):
                for a in range(4):
                    i = a%2
                    r = Q(i+1,100)
                    b = r/10
                    alpha = [Q(1,2),3][i]
                    def lag(l):
                        return (j*p[l][k] + (p[l][k-1] if k else 0))*h
                    def logistic(l,offset):
                        return sum(p[l][m]*(p[offset][k-m]+p[offset+1][k-m])
                                   for m in range(k+1))
                    num = (r-2*alpha*d)*p[a][k] + Q(4,5)*(p[a^1][k]-p[a][k])
                    num -= 8*b*d*d*lag(a)
                    num -= r*logistic(a,0)/(100*SCALE)
                    if a>=2:
                        num -= r*logistic(i,2)/(100*SCALE)
                        num -= sign*(2*alpha*p[i][k]+16*b*d*lag(i))
                    p[a].append(round(num*h/(k+1)))
            rows.append(p)
            initial = list(map(sum,p))
    return rows, (sum(initial[:2])/SCALE, sum(initial[2:])/SCALE)

if __name__ == '__main__':
    if sys.argv[1:] == ['locate']:
        l,r = Q(0),Q(1)
        for _ in range(24):
            x = (l+r)/2
            _,(y,z) = solve(x)
            if z<0: l=x
            else: r=x
        print(float(l),float(r))
    else:
        data = {}
        for v in sys.argv[1:]:
            data[v], result = solve(Q(v))
            print(v, *result)
        with open('certificate.json','w') as f:
            json.dump(data,f,indent=1)
            f.write('\n')
