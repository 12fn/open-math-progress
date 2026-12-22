from shoot import *
cases=[(0,3,1,.38,.41),(0,4,1,.32,.35),(0,5,1,.27,.32),(0,5,2,.42,.46),(0,6,1,.22,.27),(0,8,1,.17,.21),(0,8,3,.41,.45),(0,3,1,1.0645,1.0695),(1,5,1,1.0615,1.0697),(1,4,1,1.0615,1.0699),(0,7,2,.3,.42),(0,10,3,.3,.42),(0,12,5,.42,.46)]
for idx,q,p,a,b in cases:
    es=find_e(idx,L(p)/q,a,b); md=modes(es); w=np.arccos(md[1-idx][0])/(2*pi)
    A,B,C=ABC(es,None,md);D=weights(es,md)
    self_=[A,C][idx]
    print('=== idx',idx,'p/q',p,q,'h*',float(h_of_e(es)),'qw companion',float(q*w),flush=True)
    for ent in rows(q):
        k0=srcline(es,idx,ent[0]);res=[]
        for s in (L('0.002'),L('0.004')):
            k,e,r=shoot(q,ent,s,es,k0);res.append((s,k,e))
            ck=symmetry_checks(e,k,s,ent,q)
        al=[(e-es)/s**2 for s,k,e in res]
        # predicted alpha: e=es+s^2*4 self/D (unit amplitude frame), convert to first coordinate
        x=md[idx][1];y=md[idx][2]
        if ent[0]==('P',1):n2=x[0]
        elif ent[0]==('P',3):n2=y[1]
        else:
            t=np.arccos(md[idx][0])/2;n2=(FM(es)[0]@(x*np.cos(t)-y*np.sin(t)))[1]
        print(ent,'alpha',float(al[0]),float(al[1]),'pred',float(4*self_/D[idx]/n2**2),'res',r)
        print('   ',ck,flush=True)
