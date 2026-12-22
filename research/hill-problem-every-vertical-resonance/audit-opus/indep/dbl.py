from shoot import *
import sys
def line(e,idx,src):
    md=modes(e)[idx]
    if src==('P',1): return md[1]
    if src==('P',3): return md[2]
    t=np.arccos(md[0])/2;ph=-t if src[1]==1 else pi/2-t
    return FM(e)[0]@(md[1]*np.cos(ph)+md[2]*np.sin(ph))
def go(idx,p,q,a,b,ss,sweeps=True):
    es=find_e(idx,L(p)/q,a,b);md=modes(es);w=[np.arccos(m[0])/(2*pi) for m in md]
    print('=== idx',idx,p,q,'h',float(h_of_e(es)),'e',float(es),'u,w',float(w[0]),float(w[1]),'q*comp',float(q*w[1-idx]),flush=True)
    for ent in rows(q):
        l1=line(es,idx,ent[0]);l2=line(es,1-idx,ent[0]);i,j=fix[ent[0]]
        k=l1[j]/l1[i];e=es;prev=None
        for s in ss:
            s=L(s);sc=s*l1[i]
            e0=e if prev is None else es+(e-es)*(sc/prev)**2
            try:k,e,r=shoot(q,ent,sc,e0,k)
            except Exception as ex:print('fail',ex);break
            prev=sc
            # decompose
            N=np.array([[l1[i],l2[i]],[l1[j],l2[j]]]);c=solve(N,np.array([sc,sc*k]))
            print(ent,'amp',float(s),'ratio comp/sel',float(c[1]/c[0]),'t=(e-e*)/amp^2',float((e-es)/c[0]**2),'res',r,flush=True)
        ck=symmetry_checks(e,k,sc,ent,q);print('   ',{a:ck[a] for a in('T_over_q','closure','earlier','frac','start','end','sym','sv','rmin')},flush=True)
S={'13':(0,4,13,.38,.4,['.001','.003','.01','.02','.03']),
'14':(0,5,14,.415,.43,['.001','.003','.01','.02','.03']),
'37s':(0,9,37,.325,.34,['.001','.003','.01','.02']),
'37t':(1,3,37,.31,.345,['.001','.003','.01','.02']),
}
if __name__=='__main__':
    for n in sys.argv[1:]: go(*S[n])
