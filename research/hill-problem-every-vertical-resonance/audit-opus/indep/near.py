from shoot import *
import sys
def rot(e,idx): return np.arccos(modes(e)[idx][0])/(2*pi)
def info(): 
    eh=e_of_h(L('0.660449385')); md=modes(eh);print('ev2 u',float(rot(eh,0)),'slope defect',float(md[0][5]-2*eh))
    A,B,C=ABC(eh,None,md);D=weights(eh,md);x=md[0][1]
    print('alpha*',float(4*A/D[0]/x[0]**2))
    e1=e_of_h(L('0.586722665'));md=modes(e1);w1=rot(e1,1);d=L(10)**-3
    curv=(rot(e1+d,1)+rot(e1-d,1)-2*w1)/d**2*2*pi
    A,B,C=ABC(e1,None,md);O1=Om(md[1][1],md[1][2])
    print('ev1 u,w',float(rot(e1,0)),float(w1),'Om',float(O1),'C',float(C),'thetadd',float(curv),'t^2',float(8*C/O1/curv))
    e19=e_of_h(L('1.31808046'));M=FM(e19)[1];d=L(10)**-7
    def dl(e):
        M=FM(e)[1];g=(M[0,0]-M[3,3])/2;return g*g+M[0,3]*M[3,0]
    m0=(M[0,0]+M[3,3])/2
    print('ev19 m0',float(m0),'Delta',float(dl(e19)),'dDelta/de',float((dl(e19+d)-dl(e19-d))/(2*d)),'a0,b0',float(M[0,3]),float(M[3,0]),'rot',float(np.arccos(m0)/2/pi))
def ev2(p=17,q=57):
    es=find_e(0,L(p)/q,.375,.385);md=modes(es);k0=md[0][5];print('p/q',p,q,'h*',float(h_of_e(es)),'defect',float(k0-2*es))
    ks=k0;e=es;rows_=[]
    for s in (L('0.0008'),L('0.0016'),L('0.0032')):
        # high q: seed with alpha
        k,e,r=shoot(q,(('P',1),('C',1)),s,es-L('0.8735')*s*s,k0-L(1)*s*s*0)
        y=liftP(e,np.array([s,0,0,k*s],dtype=L));h=h_of_e(e);z=y[0]/np.sqrt(h);Y2=k*s;r_=z*z+s*s;LL=s*Y2
        ql=Y2-2*e*r_*s+LL*s/z**2
        ck=symmetry_checks(e,k,s,(('P',1),('C',1)),q)
        rows_.append((s,ql/s));print(' s',float(s),'alpha',float((e-es)/s**2),'q/s',float(ql/s),'cubic',float((ql/s-(k0-2*es))/s**2),'res',r)
        print('   ',{a:ck[a] for a in('T_over_q','closure','earlier','frac','start','end','sym','rmin')},flush=True)
if __name__=="__main__": info();ev2()
