// Part 3. Uniform estimates for many leaves / many other arms, the complete finite list, and the deletion rules.
// usage: deletion constants.txt certificate.txt count                      sets Sigma, n(Sigma), size of the list
// (count writes the thresholds to the file named as fourth argument; run reads them from the file named in the environment variable NSIGMA)
//        deletion constants.txt certificate.txt run from to hardfile [target]       deletion rules for the multisets number from..to-1
#include "arms.hpp"
#include <functional>
static std::vector<std::string> TY; static std::vector<std::vector<char>> OP; static int NT;
static double TARGET=2e-4;   // required margin of the deletion rules
static double lossUp(double x){ return x>0?x:0; }
static double XEX(double x0){ return x0>=1?(Iv(x0)*iexp(-Iv(x0))).hi:iexp(Iv(-1.0)).hi; } // sup x e^-x for x>=x0
struct CB{ std::vector<double> alo,ahi,blo,bhi,Jhi,IAp,IBp,IBm,sa,as; double fl; }; // cell bounds; sa: sup s/a ; as: sup a/s
static CB cb(const std::string&s){ const Branch&B=branch(s); int n=MS.n; CB r; auto rs=[&](std::vector<double>&v){ v.resize(n); }; rs(r.alo);rs(r.ahi);rs(r.blo);rs(r.bhi);rs(r.Jhi);rs(r.IAp);rs(r.IBp);rs(r.IBm);rs(r.sa);rs(r.as);
  CELLS{ double u=MS.E[i],v=MS.E[i+1]; r.alo[i]=std::max(0.0,flo(B.a,i)); r.ahi[i]=std::min(v,fhi(B.a,i)); r.blo[i]=std::max(0.0,flo(B.b,i)); r.bhi[i]=std::min(v,fhi(B.b,i));
    if(i<MS.nsmall){ Iv dd=-B.jy.dd; r.blo[i]=std::max(r.blo[i],(Iv(u)*Iv(u)/Iv(2.0)*Iv(std::max(0.0,dd.lo))).lo); r.bhi[i]=std::min(r.bhi[i],(Iv(v)*Iv(v)/Iv(2.0)*Iv(dd.hi)).hi); }
    r.IAp[i]=lossUp(fhi(B.IA,i)); double iam=lossUp(-flo(B.IA,i)); r.IBp[i]=lossUp(fhi(B.IB,i)); r.IBm[i]=lossUp(-flo(B.IB,i)); r.Jhi[i]=iam+r.IBp[i];
    // a is concave with a(0)=0: s/a increases, a/s decreases. value of a at v from the model of cell i at tau=1
    double av=B.a.c[0][i]; for(int k=1;k<=DEG;k++) av+=B.a.c[k][i]; av-=B.a.e[i]*1.001+1e-15*v+ (i<MS.nsmall?0:1e-15); 
    if(i<MS.nsmall){ Iv da=-B.jx.d; av=std::max(av,(Iv(v)*Iv(da.lo)).lo); } r.sa[i]=(Iv(v)/Iv(av)).hi; r.as[i]=i<MS.nsmall?1.0:std::min(1.0,(Iv(r.alo[i]>0?fhi(B.a,i):1)/Iv(u)).hi); }
  r.fl=B.f.lo; return r; }
// rule with constant gain and |D_X|,|D_Y|,|D_W| bounded by integrals of the step functions dx,dy,dw (each <= s)
static void boundRule(Rule&R,double gain,const std::vector<double>&dx,const std::vector<double>&dy,const std::vector<double>&dw){ int n=MS.n; setc(R.F,0);R.G=R.F;R.FH=R.F;R.GH=R.F; R.cst=Iv(gain); R.absD=true; const std::vector<double>*d[3]={&dx,&dy,&dw};
  for(int c=0;c<3;c++){ Iv s(0.0); R.K[2*c]=R.K[2*c+1]=0.5; CELLS{ double lo=s.hi; s=s+Iv(2*MS.h[i])*Iv((*d[c])[i]); double p=s.hi,r=up(p-lo); if(i<MS.nsmall){ double q=up(MS.E[i+1]*MS.E[i+1]/2); p=std::min(p,q); r=std::min(r,q);} R.Dm[2*c][i]=R.Dm[2*c+1][i]=p;R.Dr[2*c][i]=R.Dr[2*c+1][i]=r; } } }
static double leavesEstimate(const std::vector<CB>&B,int L){ int n=MS.n; double ie=iexp(Iv(-1.0)).hi; Iv loss(0.0); std::vector<double> d(n);
  CELLS{ double u=MS.E[i],v=MS.E[i+1]; Iv q=ipown(Iv(1.0)-Iv(u),L-1); double m=0; for(int t=1;t<NT;t++) if(OP[0][t]) m=std::max(m,(Iv(B[t].Jhi[i])*Iv(B[t].sa[i])/(Iv(1.0)-Iv(B[t].ahi[i]))).hi); 
    Iv t=q*(Iv(v)*(Iv(2.0)-Iv(u))+Iv(m)*Iv(ie)); loss=loss+Iv(2*MS.h[i])*Iv(t.hi); d[i]=(q*Iv(v)).hi; }
  static Rule R; boundRule(R,(EM2()-loss).lo,d,d,d); return margin(R,1.0,300); }
static double armsEstimate(const std::vector<CB>&B,const std::vector<int>&Sg,int c,int m,double target){ int n=MS.n; const CB&C=B[c]; Iv loss(0.0); std::vector<double> dx(n),dy(n); int q=m-1;
  CELLS{ double u=MS.E[i],v=MS.E[i+1],am=1,bm=1,MA=0,MB=0; for(int t:Sg){ const CB&b=B[t]; am=std::min(am,b.alo[i]); bm=std::min(bm,b.blo[i]); 
      MA=std::max(MA,(Iv(b.Jhi[i])*Iv(C.as[i])*Iv(b.sa[i])/(Iv(1.0)-Iv(b.ahi[i]))).hi);
      if(b.IBm[i]>0){ double rat; if(i<MS.nsmall){ rat=(branch(TY[c]).jy.dd/branch(TY[t]).jy.dd).hi; } else { if(!(b.blo[i]>0)) return -9; rat=(Iv(C.bhi[i])/Iv(b.blo[i])).hi; } MB=std::max(MB,(Iv(b.IBm[i])*Iv(rat)/(Iv(1.0)-Iv(b.bhi[i]))).hi); } }
    double X=ipown(Iv(1.0)-Iv(am),q).hi,Y=ipown(Iv(1.0)-Iv(bm),q).hi; double ax=(Iv(C.ahi[i])*Iv(X)).hi,by=(Iv(C.bhi[i])*Iv(Y)).hi;
    Iv t=Iv(C.IAp[i])*Iv(X)+Iv(C.IBp[i])*Iv(Y)+Iv(ax)*(Iv(2.0)-Iv(u))+Iv(by); if(q>0) t=t+Iv(MA)*Iv(XEX(dn(q*am*(1-1e-14))))+Iv(MB)*Iv(XEX(dn(q*bm*(1-1e-14))));
    loss=loss+Iv(2*MS.h[i])*Iv(t.hi); dx[i]=ax; dy[i]=std::max(ax,by); }
  static Rule R; double g=(Iv(C.fl)-loss).lo; if(g<target) return g; boundRule(R,g,dx,dy,dx); return margin(R,target,100); }
struct SetS{ std::vector<int> t; bool leaves; int n; };
int main(int argc,char**argv){ Tab T; T.read(argv[1]); initArms(); bool Eok; auto C=readCert(argv[2],Eok); std::string mode=argv[3]; if(!Eok) return 1;
  MS.sr=1.4; if(mode=="count") MS.build(1.05,.004); else MS.build(1.08,.008); if(getenv("SR")) { MS.sr=atof(getenv("SR")); MS.build(1.06,.005);} buildWeights(T,400); setDefault();
  std::set<std::pair<std::string,std::string>> has; std::set<std::string> roots; for(auto&r:C){ if(r.type=='P'){ has.insert({r.a,r.b}); has.insert({r.b,r.a}); } else roots.insert(r.a); }
  auto SA=standardArms(); std::set<std::string> ts; int nopen=0; bool longopen=false; for(size_t i=0;i<SA.size();i++) for(size_t j=i;j<SA.size();j++) if(!has.count({SA[i],SA[j]})){ nopen++; ts.insert(SA[i]); ts.insert(SA[j]); ArmInfo a,b; armOf(SA[i],a);armOf(SA[j],b); if((a.e<0?a.j>=7:a.j>=6)&&(b.e<0?b.j>=7:b.j>=6)) longopen=true; }
  TY.push_back("()"); for(auto&s:SA) if(ts.count(s)&&s!="()") TY.push_back(s); NT=TY.size(); OP.assign(NT,std::vector<char>(NT)); for(int i=0;i<NT;i++) for(int j=0;j<NT;j++) OP[i][j]=!has.count({TY[i],TY[j]});
  printf("open pairs %d, types %d, open pair of two longest arms: %s\n",nopen,NT,longopen?"YES":"no");
  if(mode=="count"){ for(int i=0;i<NT;i++){ printf("%2d %-34s open with",i,TY[i].c_str()); for(int j=0;j<NT;j++) if(OP[i][j]) printf(" %d",j); puts(""); } }
  std::vector<CB> B; for(auto&s:TY) B.push_back(cb(s));
  std::vector<SetS> sets; const char*nf="work/nsigma.txt";
  if(longopen) return 1;
  if(mode=="count"){ double ml=leavesEstimate(B,11); printf("many leaves: margin for >=11 leaves %.5f\n",ml); if(!(ml>=2e-4)) return 1; FILE*o=fopen(argc>4?argv[4]:nf,"w");
    std::vector<int> cur; int maxn=0; double minm=9;
    std::function<void(int)> rec=[&](int s){ if(!cur.empty()){ bool lf=true; for(int t:cur) if(!OP[0][t]) lf=false; int n0=-1; bool rep=false; for(int t:cur) if(OP[t][t]) rep=true;
          for(int m=std::max<int>(1,cur.size());m<=60;m++){ if(!rep&&m>(int)cur.size()){ n0=m; break; } double b=-9; for(int c:cur) { b=std::max(b,armsEstimate(B,cur,c,m,2e-4)); if(b>=2e-4) break; } if(b>=2e-4){ n0=m; minm=std::min(minm,b); break; } }
          if(n0<0){ printf("NO n FOR A SET\n"); exit(1); } maxn=std::max(maxn,n0); sets.push_back({cur,lf,n0}); fprintf(o,"%d %d %zu",n0,(int)lf,cur.size()); for(int t:cur) fprintf(o," %d",t); fprintf(o,"\n"); }
      for(int t=s;t<NT;t++){ bool ok=true; for(int x:cur) if(!OP[x][t]) ok=false; if(ok){ cur.push_back(t); rec(t+1); cur.pop_back(); } } }; rec(1); fclose(o);
    printf("sets Sigma: %zu, largest n(Sigma) %d, smallest accepted margin %.6f\n",sets.size(),maxn,minm); }
  else { FILE*f=fopen(getenv("NSIGMA")?getenv("NSIGMA"):nf,"r"); if(!f) return 1; int n0,lf,k; while(fscanf(f,"%d %d %d",&n0,&lf,&k)==3){ SetS s; s.n=n0;s.leaves=lf; for(int i=0;i<k;i++){ int t; if(fscanf(f,"%d",&t)!=1) return 1; s.t.push_back(t);} sets.push_back(s);} fclose(f); }
  // the finite list
  sets.insert(sets.begin(),SetS{{},true,1}); long N=0,inE=0; long from=0,to=0; FILE*hf=0; bool run=mode=="run"; if(run){ from=atol(argv[4]); to=atol(argv[5]); hf=fopen(argv[6],"w"); if(argc>7) TARGET=atof(argv[7]); }
  std::vector<std::vector<Prod*>> PW(NT); auto pw=[&](int t,int m)->const Prod&{ auto&v=PW[t]; while((int)v.size()<=m){ Prod*p=new Prod; if(v.empty()) unit(*p); else mulBranch(*p,*v.back(),branch(TY[t])); v.push_back(p); } return *v[m]; };
  long done=0,hard=0,byroot=0,open=0; double worst=9,worstRef=9; int last=-1; static Rule R; static Prod P,Q,D,S1; long hist[3]={0,0,0};
  for(auto&s:sets){ int k=s.t.size(); std::vector<int> m(k,1); auto each=[&](int L){ int cnt=L; for(int x:m) cnt+=x; if(cnt<2) return; std::vector<std::string> K; 
        bool e=false; if(cnt<=6){ for(int i=0;i<L;i++) K.push_back("()"); for(int i=0;i<k;i++) for(int q=0;q<m[i];q++) K.push_back(TY[s.t[i]]); e=EIDX.count(join(K)); } if(e){ inE++; return; }
        long id=N++; if(!run||id<from||id>=to) return; done++; if(K.empty()){ for(int i=0;i<L;i++) K.push_back("()"); for(int i=0;i<k;i++) for(int q=0;q<m[i];q++) K.push_back(TY[s.t[i]]); }
        std::vector<int> cand; if(L) cand.push_back(0); for(int t:s.t) cand.push_back(t); auto it=std::find(cand.begin(),cand.end(),last); if(it!=cand.end()) std::rotate(cand.begin(),it,it+1);
        double best=-9; bool ok=false; for(int pass=0;pass<2&&!ok;pass++) for(int c:cand){ bool first=true; auto put=[&](int t,int q){ if(q<=0) return; if(first){ P=pw(t,q); first=false; } else { mulProd(Q,P,pw(t,q)); P=Q; } }; 
            put(0,L-(c==0)); for(int i=0;i<k;i++) put(s.t[i],m[i]-(s.t[i]==c)); if(first) unit(P);
            mulBranch(D,P,branch(TY[c])); addProd(D,-1,P); // difference of the products at w
            Fn&a=S1.X,&b=S1.Y; static Fn A,Bb; Iv f; rootOf(D,A,Bb,S1.PX,S1.PY,f,true); S1.PZ=S1.PY; setc(a,0);axpy(a,-1,A); setc(b,0);axpy(b,-1,Bb); S1.Z=a;axpy(S1.Z,1,b); S1.sf=f;
            S1.jx.dd=-D.jx.d; S1.jy.dd=-(D.jy.d-D.jz.d); S1.jz.dd=S1.jx.dd+S1.jy.dd; makeRule(R,S1);
            double g=margin(R,TARGET,pass==0?0:200); best=std::max(best,g); if(g>=TARGET){ ok=true; last=c; hist[pass]++; break; } }
        if(ok) worst=std::min(worst,best); else { hard++; std::string str=canon(join(K)); bool r=roots.count(str); if(r) byroot++; else { open++; printf("NOT COVERED %s best deletion margin %.6f\n",str.c_str(),best); } fprintf(hf,"%s %d %.6f\n",str.c_str(),(int)r,best); } };
      std::function<void(int,int)> rec=[&](int i,int left){ if(i==k){ for(int L=0;L<=(s.leaves?(OP[0][0]?10:1):0);L++) each(L); return; } int mx=OP[s.t[i]][s.t[i]]?left-(k-1-i):1; for(int q=1;q<=mx;q++){ m[i]=q; rec(i+1,left-q); } };
      int tot=s.n-1; if(k==0){ for(int L=2;L<=10;L++) each(L); } else if(tot>=k) rec(0,tot); if(run&&N>=to) break; }
  if(!run) printf("finite list: %ld multisets (and %ld members of E left out)\n",N,inE);
  else { printf("multisets %ld..%ld: %ld tested, deletion rule %ld (first pass %ld, optimised %ld), root rule of the certificate %ld, not covered %ld; smallest accepted deletion margin %.6f\n",from,to,done,done-hard,hist[0],hist[1],byroot,open,worst); fclose(hf); }
  return open!=0; }
