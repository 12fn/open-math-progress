"""Small direct enumerations, atlas checks for snubs, and threshold comparisons."""
import json
from itertools import product
from math import prod
from geometry import words,atlas_check,keys,pairs,delta
def snubs(atlas):
    def xy(v,x,y):return v%2+2*x,v//2+2*y
    def tri(v,x,y):return v+1+3*x-y,x+2*y
    for name,coords in [('Q',xy),('H',tri)]:
        for face in atlas[name]:
            P=[coords(*v) for v in face]
            for (x,y),(u,v) in pairs(P):
                a,b=u-x,v-y
                if name=='Q':
                    if abs(a)+abs(b)==1:continue
                    assert abs(a)==abs(b)==1
                    assert min(x,u)%2==min(y,v)%2==(a*b<0)
                else:
                    assert (x-3*y)%7 and a*a-a*b+b*b==1
            if name=='H' and len(face)==6:
                assert all(x*x-x*y+y*y==1 for x,y in P)
        # degree 5 and inclusion give equality with these two explicit graphs
    assert {(x-3*y)%7 for x,y in [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]}==set(range(1,7))
def small(c):
    chain=[0,0];count=0
    for d in range(11):
        for a in product(*map(range,[3,5,3,5,3])):
            if d==0 and any(x==y==0 for x,y in zip(a,a[1:])):continue
            rev=[k-u for k,u in zip([2,4,2,4,2],a)]
            if d==10 and any(x==y==0 for x,y in zip(rev,rev[1:])):continue
            if d==0:chain[a[-1]==0]+=1
            count+=1
    assert chain==c['chain'] and count==c['block']<9*805
    assert len(c['groups'])==2
    for (d,t,M,B),params in zip(c['groups'],[(3,6),(4,4)]):
        assert (d,t)==params and 1+t*(d-1)<=13
        g=[s for s in product([1,2],repeat=d) if len(set(s))>1]
        assert len(g)==M and (1,1)+(2,)*(d-2) in g
        assert sum(any(x!=(1,1)+(2,)*(d-2) for x in z) for z in product(g,repeat=t))==B<M**t
    assert 14**3<2**6*7**2
def compare(bounds,c):
    h=10**6
    lo,hi=c['decorated']
    assert 0<lo and lo**3<9*bounds['T']['L']*h*h<9*bounds['T']['U']*h*h<hi**3
    assert bounds['dtdT']['L']<lo<hi<bounds['dtdT']['U']
    assert set(keys)==set(bounds)
    dual=dict(T='dT',S='S',dT='T')
    for name,fig in words.items():
        u=bounds[name]['U']
        v=bounds[dual.get(name,'d'+name)]['U']
        assert u**24<h**24*prod((p-1)**(24//p) for p in fig)
        assert v**(len(fig)-2)<h**(len(fig)-2)*(len(fig)-1)**2
    for n,k,m in [('tmT',12,7147),('dtdT',3,36),('dtS',2,14),('dtmT',2,14)]:
        assert bounds[n]['U']**k<h**k*m
    for name,k,m,d,t in [('dtdT',3,36,6,39),('dtS',2,14,4,26)]:
        g=6 if d==6 else 14
        assert bounds[name]['U']**(k*t)*g**(d*k)<h**(k*t)*m**t*(g**d-1)**k
    for a in words:
        for b in words:
            if len(words[a])<len(words[b]):
                assert bounds[a]['U']<bounds[b]['L']
                assert bounds[dual.get(b,'d'+b)]['U']<bounds[dual.get(a,'d'+a)]['L']
    assert bounds['mT']['U']*1000<2632503652 and bounds['mT']['L']*1000>2481974714
    assert bounds['E']['L']*1000>3142411228
    assert bounds['S']['U']**13<930550*h**13
if __name__=='__main__':
    c=json.load(open('local.json'))
    snubs(atlas_check());small(c);compare(json.load(open('bounds.json')),c)
    print('local counts, snubs, thresholds and degree comparisons passed')
