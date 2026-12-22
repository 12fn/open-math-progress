"""Standalone rational check of the analytic certificate and row properties."""
import json
import sys
from fractions import Fraction as Q
from itertools import combinations

def need(ok, why):
    if not ok:
        raise ValueError(why)

def verify(weights):
    I=range(5)
    p=[Q(1,100),Q(1,4),Q(3,10),Q(1,3),Q(99,100)]
    pairs=list(combinations(I,2))
    need(all(p[i]<p[j] for i,j in pairs),'order')
    # Reconstruct by ratios, fixing the smallest power at each row end.
    w=[2,497,2,497,2]
    need(type(weights)==list and len(weights)==5,'rows')
    for i,r in enumerate(weights):
        need(type(r)==list and len(r)==5 and all(type(a)==int and a>0 for a in r),'entries')
        need(r[0 if i>=2 else 4]==2,'normalization')
        for j in range(4):
            need(Q(r[j+1]*w[j],r[j]*w[j+1])==Q(100000)**(i-2),'tilt')
    P=[[Q(a,sum(r)) for a in r] for r in weights]
    M=[[Q(99,100)*q+Q(1,500) for q in r] for r in
       [[1,0,0,0,0]]*2+[[0,Q(1,2),0,Q(1,2),0]]+[[0,0,0,0,1]]*2]
    # Original probabilities in the same b,l,s,r,g indexing as M.
    old=[p[0],p[1],Q(1,2),p[3],p[4]]
    need(max(sum(abs(x-y) for x,y in zip(M[i],M[j]))/(2*abs(old[i]-old[j]))
             for i,j in pairs)==Q(297,25),'original row variation')
    alpha=Q(1,2)
    need((1-alpha)**2/(2*alpha*(2-alpha))==Q(1,6),'sufficient constant')
    for A in (M,P):
        need(all(sum(r)==1 and min(r)>0 for r in A),'Markov')
        need(A[2]==[Q(x,1000) for x in w] and A[0][0]>=Q(124,125)
             and A[1][0]>=Q(124,125) and A[3][4]>=Q(124,125),'row bounds')
        need(all(sum(A[i][k:])<=sum(A[j][k:]) for i,j in pairs for k in I),'FOSD')
    need(all(P[i][a]*P[j][b]>P[i][b]*P[j][a] for i,j in pairs for a,b in pairs),'TP2')
    pi=[w[i]*sum(weights[i])*Q(100000)**(-2*abs(i-2)) for i in I]
    need(all(pi[i]*P[i][j]==pi[j]*P[j][i] for i,j in pairs),'balance')

    # Affine slacks on T >= 1. Checking at 1 and comparing slopes suffices.
    L=lambda t: Q(t+3,10)
    U=lambda t: 3*(t+2)
    D=lambda t,x: (99*(L(t)+2*t*x)+U(t))/200
    eps=Q(1,125)
    def slacks(t):
        return [U(t)-L(t)-2*t, U(t)-Q(U(t+1),2), U(t)-2*t-Q(U(1),2),
                L(t)-D(t+1,eps), L(t)+2*t-D(t+1,1), L(t)-D(1,0),
                L(t)-Q(2*t+D(1,0),100)-Q(99,100)*D(t+1,0)]
    need(all(0<=x<=y for x,y in zip(slacks(1),slacks(2))),'affine inequalities')
    need([(x,y-x) for x,y in zip(slacks(1),slacks(2))] == [
        (Q(33,5),Q(9,10)), (3,Q(3,2)), (Q(5,2),1),
        (Q(3833,50000),Q(1379,50000)), (Q(9,80),Q(2091,2000)),
        (Q(157,1000),Q(1,10)), (Q(14629,200000),Q(3229,200000))], 'slack table')
    need(D(3,eps)==Q(4947,12500)<1,'low skip')
    need((4+D(1,0)+2*D(3,0))/3==Q(4987,3000)<Q(29,10),'high send')
    need(Q(124,125)*6*p[4]>Q(29,5),'tomorrow')
    need((499*D(3,eps)+501*D(3,1))/1000==Q(5849457,3125000)
         <Q(19,10)<Q(497,1000)*(1+Q(29,10)),'root')
    print('ACCEPT analytic inequalities, stochastic order, strict TP2 and detailed balance')

if __name__=='__main__':
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else 'ordered.json') as f:
            verify(json.load(f))
    except ValueError as error:
        sys.exit('REJECT: '+str(error))
