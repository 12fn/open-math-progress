from mirror import *
from itertools import product
f=F
def ident(m):
    """name pleats by position rel. to centers"""
    c0,c1=m.centers[0],m.centers[1];nm={}
    for e in m.pl:
        p=m.P[e];cx=sum(v[0] for v in p)/len(p);cy=sum(v[1] for v in p)/len(p)
        D=m.Ds[e]
        if len(D)==2: nm['H']=e;continue
        def cen(d): q=m.P[d];return (sum(v[0] for v in q)/len(q))
        L=cen(D[0])==c0[0]
        xs=[v[0] for q in m.P for v in q];horiz=min(xs) in [v[0] for v in p] and min(xs)!=0 and len({v[0] for v in p if v[0]==min(xs)})and sum(v[0]==min(xs) for v in p)==2 or sum(v[0]==max(xs) for v in p)==2
        if L: nm['Wx' if horiz else ('U' if cy>0 else 'J')]=e
        else: nm['Ex' if horiz else ('V' if cy>0 else 'K')]=e
    assert len(nm)==7;return nm
def count(d,mar,k=1):
    m=Mirror([f(0),f(d)],[f(0)],tuple(map(f,mar)),k);S=m.solver();c=0;agree=True;good=[]
    nm=ident(m)
    for w in product((0,1),repeat=7):
        sg=dict(zip(m.pl,w));r=m.solve(S,sg);c+=r
        g={a:sg[e] for a,e in nm.items()}
        ru=(g['U']!=g['V'])
        r2=(g['J']!=g['H'] if g['U']==g['H'] else True) and (g['K']!=g['H'] if g['V']==g['H'] else True)
        if r!=(ru and r2): agree=False
        if r: good.append(g)
    return c,agree,good
if __name__=='__main__':
    for d in (f(201,100),f(21,10),f(9,4),f(7,3),f(5,2),f(8,3),f(11,4),f(299,100),3):
        c,a,_=count(d,(2,)*4);print('pitch',d,'margins 2: folds',c,'matches Prop 5 rule',a)
    print('margin dependence at pitch 5/2 (l,r,b,t):')
    for mar in [(2,2,2,3),(2,2,2,f(3,2)),(2,2,2,f(5,4)),(2,2,f(3,2),2),(2,2,f(5,4),2),(2,2,f(11,10),f(11,10)),(f(11,10),f(11,10),2,2),(9,9,9,9),(2,2,2,f(8,5)),(2,2,f(5,4),f(8,5))]:
        c,a,_=count(f(5,2),mar);print([str(x) for x in mar],c,a)
    for k in (f(3,2),2): 
        for g in (f(1,10),f(1,2),f(9,10),1): print('k',k,'gap',g,count(f(k)+1+g,(k+1,)*4,k)[0])
    # single twist k<1
    m=Mirror([0],[0],(3,)*4,f(9,10));S=m.solver();print('k=.9 single margins 3',m.stats,sum(m.solve(S,dict(zip(m.pl,w))) for w in product((0,1),repeat=4)))
    m=Mirror([0],[0],(f(11,10),)*4,f(9,10));S=m.solver();print('k=.9 single margins 1.1',sum(m.solve(S,dict(zip(m.pl,w))) for w in product((0,1),repeat=4)))
