from planref import *
n=0
for l in open(W+'joins.txt'):
    z=list(map(int,l.split())); p,e=z[:2]; q=p**e
    F=field(p,tuple(z[2:2+e])); d=z[2+e:8+e]; P=join(F,d,z[8+e:]); assert testjoin(F,d,P) is not None,q; n+=q>=17
print('all listed joins: one cycle and the six bijections hold; orders >= 17:',n)
