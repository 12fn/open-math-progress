"""Rigorous existence, symmetry, speeds, energies and positive definiteness at mu=3.12 exactly."""
from rigorous import *
m=Q.minima(3.12,40); s=[]
for e,v in m:
    if all(abs(e-f)>1e-7 for f,_ in s): s.append((e,v))
res=[]
for name,(e,v) in zip(('A','S'),s):
    X=Q.newton(Q.seed(v,3.12),mp.mpf('3.12'),v.tolist()); z=Q.config(X)[:,2]
    if name=='A': i0=[i for i in range(N) if min(abs(z[i]-z[j]) for j in range(N) if j!=i)>1e-4][0]
    else: i0=int(np.argmax(z))
    X=rotate_to_mirror(X,i0); c=Q.config(X)
    def perm(g): 
        p=[int(np.argmin(np.linalg.norm(c-g*q,axis=1))) for q in c]; assert sorted(p)==list(range(N)); return p
    sy={'mirror':np.array([1,-1,1.])}; 
    if name=='S': sy['halfturn']=np.array([-1,-1,1.])
    # symmetrise centre and reference exactly (dyadic arithmetic), so that symmetry images solve the same system
    x=[A(t).mid() for t in X]; x[33]=arb(0)
    grp=[(list(range(N)),np.array([1,1,1.]))]+[(perm(g),g) for g in sy.values()]
    if name=='S': g=np.array([-1,1,1.]); grp.append((perm(g),g))
    y=list(x)
    for i in range(N):
        for k in range(3): y[3*i+k]=(sum((x[3*p[i]+k]*int(g[k]) for p,g in grp),arb(0))/len(grp)).mid()
        y[24+i]=(sum((x[24+p[i]] for p,g in grp),arb(0))/len(grp)).mid()
    for p,g in grp:
        for i in range(N):
            for k in range(3): assert y[3*p[i]+k]*int(g[k])==y[3*i+k]
    ref=[[y[3*i+k] for k in range(3)] for i in range(N)]
    r=arb('1e-12'); out=cell(lambda X,p:sysarb(X,p,ref),y,([arb(0)]*34,arb('3.12')),0,r); assert out
    box,rad,_,_=out
    # image under each symmetry: v->g v_perm, lambda permuted, w same, alpha -> det(g) alpha: same system, same ball => fixed
    assert box[33].contains(0)
    print('\n',name,'unique zero in sup-ball radius 1e-12, enclosure radius',rad.str(3),'symmetries:',list(sy))
    print('  w =',box[32].str(25)); 
    En=-sum(((1-sum((box[3*i+k]*box[3*j+k] for k in range(3)),arb(0))).log() for i in range(N) for j in range(i)),arb(0))/2; print('  H =',En.str(22)); res.append(En)
    hts=[box[3*i+2] for i in range(N)]; groups=[]
    for i in range(N):
        for g in groups:
            if not (hts[i]-hts[g[0]]>0 or hts[i]-hts[g[0]]<0): g.append(i); break
        else: groups.append([i])
    print('  height classes (separated rigorously):',[(len(g),hts[g[0]].str(8)) for g in groups],' off axis:',all(h<1 and h>-1 for h in hts))
    print('  negative pivots: dZ-slice(14):',inertia(box,False),' dJ-slice(12):',inertia(box,True)); 
print('\nH_S-H_A =',(res[1]-res[0]).str(15))
