from t7 import *
for k,l in ((1,f(1,2)),(1,f(1,5)),(f(3,2),f(1,2))):
    for arm in (f(1,2),1,f(5,4),f(3,2),2,3,5):
        m=Gen(*rectgrid(k,(arm,l,arm),(arm,arm)));S=m.solver()
        ws=list(product((0,1),repeat=7));print('k',k,'l',l,'arm',arm,sum(S.solve(m.assum(dict(zip(m.pl,w)))) for w in ws),'/128')
for l,hor in ((f(1,2),3),(1,3),(f(3,2),3)):
    m=Gen(*rectgrid(1,(hor,l,hor),(3,3,3)));S=m.solver();print('2x2 same hand, one short column gap',l,sum(S.solve(m.assum(dict(zip(m.pl,w)))) for w in product((0,1),repeat=12)),'/4096')
