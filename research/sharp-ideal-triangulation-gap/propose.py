"""Optional. Find multipliers and branching choices for check.py by numerical
optimisation. Run: python3 -B propose.py NEWFILE"""
from check import Proof, EDGES, TARGET, DEN, U, lower
from math import pi, sqrt, atan2, exp, log
import json
import sys
R = pi/3
def solve(A,b):
    d = len(A)
    for i in range(d):
        A[i][i] += 1e-8
        for j in range(i):
            m = A[i][j]/A[j][j]
            if m:
                for k in range(j+1,d):
                    A[i][k] -= m*A[j][k]
                b[i] -= m*b[j]
    for i in reversed(range(d)):
        b[i] = (b[i]-sum(A[i][j]*b[j] for j in range(i+1,d)))/A[i][i]
    return b

def vector(n,C):
    d = len(C)
    B = [[[0]*d for _ in range(3)] for _ in range(n)]
    for j,L in enumerate(C):
        for e in L:
            a,b = EDGES[e%6]
            B[e//6][(a^b)-1][j] += 1
    weights = [1]*n
    if len(C[1])<7:
        B.append([[0]*d for _ in range(3)])
        B[-1][0][1] = 2
        weights.append((7-len(C[1]))/2)
    active = [[[j for j in range(d) if p[j]!=q[j]]
               for p,q in zip(r,r[1:]+r[:1])] for r in B]
    y = [0.]*d
    for _ in range(15):
        g = [R,-R]+[0.]*(d-2)
        H = [[0.]*d for _ in range(d)]
        dev = []
        for row,m,tags in zip(B,weights,active):
            s = [exp(sum(a*b for a,b in zip(r,y))) for r in row]
            area = sqrt(sum(s)*(sum(s)-2*s[0])*(sum(s)-2*s[1])*(sum(s)-2*s[2]))
            for i in range(3):
                cot = (s[i-1]**2+s[i-2]**2-s[i]**2)/area
                x = atan2(1,cot)-R
                dev.append(x)
                for j,a in enumerate(row[i]):
                    g[j] -= x*a*m
                p,q = row[i-2],row[i-1]
                for j in tags[i-2]:
                    for k in tags[i-2]:
                        H[j][k] += cot*m*(p[j]-q[j])*(p[k]-q[k])
        if max(map(abs,g))<1e-8: break
        delta = solve(H,g)
        f = min([1.] + [.2/abs(b) for b in delta if b])
        y = [a+b*f for a,b in zip(y,delta)]
        if max(map(abs,y)) > .28: return [round(x*DEN*.28/max(map(abs,y))) for x in y],dev
    return [round(x*DEN) for x in y],dev

class Make(Proof):
    def read(self,n,C,paths):
        y,dev = vector(n,C)
        # Try coarse multipliers to improve cache reuse.
        for grid in (5000,100,1):
            r = [round(x/grid)*grid for x in y]
            if lower(n,C,r)>TARGET: break
        else:
            if paths is None:
                r = -1
            else:
                def score(pair):
                    a,_ = pair
                    def angle(i):
                        x,z = EDGES[i%6]
                        return dev[3*(i//6)+(x^z)-1]
                    return 2.5**len(a)*abs(sum(map(angle,a)))
                if not paths: raise RuntimeError(('closed',n,y,lower(n,C,y)/U))
                r = max(paths,key=score)[1][0]
        print(json.dumps(r,separators=(',',':')),file=self.stream)
        return r

if __name__=='__main__':
    if len(sys.argv)!=2: sys.exit('usage: python3 -B propose.py NEWFILE')
    with open(sys.argv[1],'x') as output:
        proof = Make(output)
        proof.start()
    print(proof.stats,'weakest',proof.weak)
