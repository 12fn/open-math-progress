from shoot import *
from dbl import line
for idx,p,q in ((0,11,40),(1,14,51)):
    e19=e_of_h(L('1.318080460'));es=find_e(idx,L(p)/q,L('1.0665'),e19-L('1e-9'));md=modes(es)
    print('=== idx',idx,p,q,'h*',float(h_of_e(es)),'h19-h*',1.31808046-float(h_of_e(es)),'q*comp',float(q*np.arccos(md[1-idx][0])/2/pi),flush=True)
    for ent in rows(q):
        l1=line(es,idx,ent[0]);i,j=fix[ent[0]]
        l1=l1/max(abs(l1))
        for s in (L('.0001'),L('.0002')):
            k,e,r=shoot(q,ent,s*l1[i],es,l1[j]/l1[i],tol=1e-20);ck=symmetry_checks(e,k,s*l1[i],ent,q)
            print(ent,'s',float(s),'slope',float(k),'line',float(l1[j]/l1[i]),'(e-es)/s^2',float((e-es)/s**2),'res',r,{a:ck[a] for a in('T_over_q','closure','earlier','frac','sym','rmin')},'vel',ck['start'][1],ck['end'][1],flush=True)
