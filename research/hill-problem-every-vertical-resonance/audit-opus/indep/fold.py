from shoot import *
from dbl import line
import sys
p,q=10,123
e1=e_of_h(L('0.586722665'))
side=int(sys.argv[1])
es=find_e(1,L(p)/q,e1,e1+side*L('.012'))
md=modes(es);print('side',side,'h*',float(h_of_e(es)),'e*-e1',float(es-e1),'q*u',float(q*np.arccos(md[0][0])/2/pi),flush=True)
for ent in rows(q):
    l1=line(es,1,ent[0]);l2=line(es,0,ent[0]);i,j=fix[ent[0]]
    for s in (L('.01'),L('.03')):
        eg=e1+side*np.sqrt((es-e1)**2+L('.30652')*s*s)
        k,e,r=shoot(q,ent,s*l1[i],eg,l1[j]/l1[i],tol=1e-20)
        ck=symmetry_checks(e,k,s*l1[i],ent,q)
        print(ent,'s',float(s),'((e-e1)^2-(e*-e1)^2)/s^2',float(((e-e1)**2-(es-e1)**2)/s**2),'model .30652','res',r,{a:ck[a] for a in('T_over_q','closure','earlier','frac','sym','rmin')},flush=True)
