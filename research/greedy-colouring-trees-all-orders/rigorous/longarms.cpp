// Parts 4 and 5. Long arms, base trees, E closed.   usage: longarms constants.txt [jmax]
#include "arms.hpp"
#include <functional>
static Prod S1,D; static Rule R;
// D := single branch s as a one-element multiset times w, added
static void addSingle(double w,const std::string&s,bool first){ const Branch&B=branch(s); if(first){ setc(D.X,0);D.Y=D.Z=D.PX=D.PY=D.PZ=D.X; Jet o{Iv(0.0),Iv(0.0),Iv(0.0)}; D.jx=D.jy=D.jz=o; D.sf=Iv(0.0);} static Prod P,U; unit(U); mulBranch(P,U,B); addProd(D,w,P); }
int main(int argc,char**argv){ Tab T; T.read(argv[1]); initArms(); int jm=argc>2?atoi(argv[2]):30; MS.sr=1.4; MS.build(1.08,.008); buildWeights(T,400); setDefault();
  // E closed: the part below any vertex with >=2 children is in E
  bool closed=true; std::function<void(const std::string&)> chk=[&](const std::string&s){ auto k=kids(s); if(k.size()>=2&&!EIDX.count(s)) closed=false; for(auto&x:k) chk(x); }; for(auto&e:EXC) chk(e); printf("E closed: %s\n",closed?"yes":"NO");
  double worstAll=0,worst7=0,dmax=0,worstText=0; bool ok=true;
  for(int fam=-1;fam<15;fam++){ std::string e=fam<0?"()":EXC[fam]; int off=fam<0?-1:0; int i0=fam<0?7:6; auto arm=[&](int j){ return thread(j+off,e); };
    double fw=0; int fj=0,fq=0; double w7=0;
    for(int j=i0+2;j<=jm;j++){ double best=-9; int bq=0; auto tryq=[&](int q,int it){ addSingle(1,arm(j),true); addSingle(-q/1024.0,arm(i0),false); addSingle(-(1024-q)/1024.0,arm(i0+1),false); makeRule(R,D); double m=margin(R,1.0,it); if(m>best){best=m;bq=q;} };
        for(int st=128,c=512,lo=0,hi=1024;st>=1;st/=4){ for(int q=lo;q<=hi;q+=st) tryq(q,0); c=bq; lo=std::max(0,c-st); hi=std::min(1024,c+st); } tryq(bq,100);
        if(-best>fw){ fw=-best; fj=j; fq=bq; } if(j<=i0+8) w7=std::max(w7,-best);
        // size of the text's expression without penalties at the same q
        const Branch&x=branch(arm(j)),&u=branch(arm(i0)),&v=branch(arm(i0+1)); double q=fq/1024.0,s=std::fabs(x.f.lo-q*u.f.lo-(1-q)*v.f.lo); int n=MS.n; auto L1=[&](const Fn&a,const Fn&b,const Fn&c){ double t=0; CELLS t+=2*MS.h[i]*std::fabs(a.c[0][i]-q*b.c[0][i]-(1-q)*c.c[0][i]); return t; }; s+=L1(x.IA,u.IA,v.IA)+L1(x.IB,u.IB,v.IB)+L1(x.a,u.a,v.a)+L1(x.b,u.b,v.b); if(j<=i0+8) worstText=std::max(worstText,s); }
    printf("%-26s lengths %d,%d: f(T_j) >= q f(T_i)+(1-q) f(T_i+1) - %.7f for all j<=%d (worst j=%d, q=%d/1024; first seven %.7f)\n",e.c_str(),i0,i0+1,fw,jm,fj,fq,w7); worstAll=std::max(worstAll,fw); worst7=std::max(worst7,w7);
    // change from j=14 on and from jm on
    const Branch&x=branch(arm(14)),&y=branch(arm(jm)),&z=branch(arm(jm-1)); double d=0; int n=MS.n; for(int i=0;i<n;i++) for(auto p:{std::make_pair(&x.a,&y.a),std::make_pair(&x.b,&y.b),std::make_pair(&x.IA,&y.IA),std::make_pair(&x.IB,&y.IB)}) d=std::max(d,std::fabs(p.first->c[0][i]-p.second->c[0][i]));
    dmax=std::max(dmax,std::max(d,std::fabs(x.f.lo-y.f.lo))); static Fn g; Iv t=integ(y.IA,g); Iv inc=EM2()-t; if(std::max(std::fabs(inc.lo),std::fabs(inc.hi))>1e-6) { ok=false; printf("increment of f not small: %g %g\n",inc.lo,inc.hi); } (void)z; }
  printf("largest error, one long arm: %.7f (first seven: %.7f); twice: %.7f < 0.0002: %s\n",worstAll,worst7,2*worstAll,2*worstAll<2e-4?"yes":"NO"); ok=ok&&2*worstAll<2e-4;
  printf("largest change of f and of the functions between j=14 and j=%d (midpoints, not rigorous): %.3g ; text expression without penalties, first seven: %.3g\n",jm,dmax,worstText);
  Iv v0=Iv(6.0)*EM2()-Iv(13.0)/Iv(24.0); double mn=9; printf("f(p_2)-v0 in [%.9f,%.9f]\n",(branch("(())").f-v0).lo,(branch("(())").f-v0).hi); if(!((branch("(())").f-v0).lo>0)) ok=false;
  for(int j=3;j<=jm;j++) mn=std::min(mn,(branch(thread(j-1,"()")).f-v0).lo); printf("min f(p_j)-v0, 3<=j<=%d: %.6f\n",jm,mn); if(!(mn>1e-3)) ok=false; 
  mn=9; int eq=0; std::vector<int> want={1,2,2}; for(size_t q=0;q<EXC.size();q++) for(int j=1;j<=jm;j++){ std::string s=thread(j,EXC[q]); Iv d=branch(s).f-v0; bool spider=(s=="(((())(())))")||s==thread(2,EXC[1])||s==thread(1,EXC[2]); if(spider){ eq++; printf("spider 1,2,2 rooted as %s: f-v0 in [%.2g,%.2g]\n",s.c_str(),d.lo,d.hi); } else mn=std::min(mn,d.lo); }
  printf("other trees (j,e), 1<=j<=%d: min f-v0 = %.6f\n",jm,mn); if(!(mn>1e-3)||eq!=2) ok=false; printf(ok&&closed?"PARTS 4,5 OK\n":"PARTS 4,5 NOT PROVED\n"); return !(ok&&closed); }
