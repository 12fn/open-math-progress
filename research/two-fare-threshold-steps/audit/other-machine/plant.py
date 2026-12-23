import subprocess,sys,os,time
S,D=sys.argv[1:3]; PY=sys.executable
def mk(name,edits,script,args):
    d=os.path.join(D,'plants',name); os.makedirs(d,exist_ok=True)
    for f in ('dp_exact.py','check_proof.py','check_limits.py','gauge_dp.cpp'):
        s=open(os.path.join(S,f)).read()
        if f=='check_proof.py':
            i=s.index('SETS=[');k=s.index('\n',i); s=s[:i]+"SETS=[('1','1','2','1')]"+s[k:]
            s=s.replace("for l1,l2 in (('1','1'),('1','3'),('2','1')):","for l1,l2 in (('1','1'),):")
        if f=='check_limits.py': s=s.replace("for raw in (('1','1','2','1'),('1','3','2','1'),('1','1','10','1')): wave","for raw in (('1','1','2','1'),): wave").replace("for raw in (('1','1','2','1'),('1','3','2','1'),('2','1','5','1')):","for raw in (('1','1','2','1'),):").replace("(0,1,4,9)","(0,4)")
        for g,a,b in edits:
            if g==f: assert s.count(a)>=1,(name,a); s=s.replace(a,b)
        open(os.path.join(d,f),'w').write(s)
    subprocess.run(['g++','-O2','-o',d+'/gauge_dp',d+'/gauge_dp.cpp'],check=True)
    t=time.time(); r=subprocess.run([PY,'-I','-B','-c','import sys;sys.path.insert(0,%r);sys.argv=[%r]+%r;exec(compile(open(%r).read(),%r,"exec"),{"__name__":"__main__","__file__":%r,"__debug__":True})'%(d,script,args,d+'/'+script,script,d+'/'+script)],capture_output=True,text=True)
    e=r.stderr.strip().split('\n'); print('%-28s exit %d %4.0fs | %s | %s'%(name,r.returncode,time.time()-t,r.stdout.strip().split('\n')[-1][:80],[l.strip()[:110] for l in e if 'line' in l][-1:]+[e[-1][:110]]),flush=True)
P='check_proof.py';L='check_limits.py';B='dp_exact.py';A='gauge_dp.cpp'
mk('base_proof',[],P,['quick'])
mk('base_limits',[],L,['100'])
mk('B_rate_low_fare_x1.001',[(B,'s=(g2*a2)//b2;','s=(g2*a2*1001)//(b2*1000);')],L,['100'])
mk('A_mixed_cell_E_n_index',[(A,'E=expl(l2*(t-de*(m+1)))','E=expl(l2*(t-de*m))')],L,['100'])
mk('wave_intercept_a',[(L,'mp.exp(l2*z)*ps','mp.exp(l2*z)*2*ps')],L,['100'])
mk('63_sign',[(L,'a*l1*t*H0','a*l2*t*H0*2')],L,['100'])
mk('super_C2_no_sqrt',[(P,'s.C2=p.d*mp.sqrt(2*mp.pi*l)*p.x**l','s.C2=p.d*mp.sqrt(mp.pi*l)*p.x**l')],P,['quick'])
mk('sub_C1_double',[(P,'s.C1=p.d*mp.exp((1-p.x)*l);','s.C1=p.d*mp.exp((1-p.x)*l)*1.01;')],P,['quick'])
mk('delta_1pct',[(P,'s.de=1/s.a;','s.de=1.01/s.a;')],P,['quick'])
