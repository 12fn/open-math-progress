// Self test (plain double, not part of the proof): 1. the interval bound evalStrat against direct evaluation of (2) at points;
// 2. exact values f(T)-sum p f(T') for random surroundings; 3. the bounds of Proposition 5 on random trees.
#include "arms.hpp"
#include <random>
static std::mt19937_64 G(12345);
static double ev(const Fn&f,double t){ int n=MS.n,i=0; while(i<n-1&&t>=MS.E[i+1]) i++; double tau=(t-(MS.E[i]+MS.E[i+1])/2)/MS.h[i],v=0; for(int k=DEG;k>=0;k--) v=v*tau+f.c[k][i]; return v; }
static double psi0(double th,double eta){ double g=eta>1e-12?std::log1p(eta)/eta:1; double x=th*g; return x<1?(-std::log(x)-1)/g+th:0; }
static double Adir(int k,double th,double q,double s){ if(q<=s) return th*std::pow(q/s,k); double r=0; const int N=300; for(int i=0;i<N;i++){ double z=std::pow((i+.5)/N,1.0/k); r+=psi0(th,s*(1-z)/(1-s)); } return r/N; }
static std::string rnd(int n){ if(n==1) return "()"; std::vector<std::string> k; int r=n-1; while(r>0){ int q=1+G()%r; if(G()%3==0) q=std::min(q,2); k.push_back(rnd(q)); r-=q; } return join(k); }
int main(int argc,char**argv){ Tab T; T.read(argv[1]); initArms(); bool Eok; auto C=readCert(argv[2],Eok); MS.sr=1.4; MS.build(1.08,.008); buildWeights(T,400); setDefault(); int n=MS.n;
  // recover the option of DEFAULT on every cell from the weights
  std::vector<std::array<const Opt*,6>> op(n); for(int l=1;l<n;l++) for(int c=0;c<6;c++) for(auto o:OPT[c]) if(DEFAULT.e[c].Nm[l]==o->Nm[l]&&DEFAULT.e[c].Mm[o->kp][l]==o->Mm[l]) op[l][c]=o;
  Prod*D=new Prod,*P=new Prod; Rule*R=new Rule; double mingap=9,maxgap=-9,mintree=9; int below=0,trees=0; std::vector<double> xs; for(int i=0;i<60;i++) xs.push_back((i+.5)/60); xs.push_back(1); xs.push_back(1e-3); xs.push_back(5e-3);
  for(int it=0;it<40;it++){ const CertRule&r=C[G()%C.size()]; std::vector<std::string> K={r.a}; if(r.type=='P') K.push_back(r.b); prodOf(K,*D); for(auto&[w,Q]:r.rhs){ prodOf(Q,*P); addProd(*D,-w/1048576.0,*P); } makeRule(*R,*D); int a,b; double lb=evalStrat(*R,DEFAULT,a,b);
    // direct penalties: s on a fine midpoint grid (12 per cell)
    static std::vector<double> S,W; static std::vector<std::array<double,6>> CC,DD; static std::vector<int> L; S.clear();W.clear();CC.clear();DD.clear();L.clear(); Fn wd=D->Y; axpy(wd,-1,D->Z);
    for(int l=1;l<n;l++) for(int q=0;q<4;q++){ double s=MS.E[l]+2*MS.h[l]*(q+.5)/4; S.push_back(s);W.push_back(MS.h[l]/2);L.push_back(l); std::array<double,6> c,d; for(int z=0;z<6;z++) c[z]=T.val(op[l][z]->fn,s).lo; double x=ev(D->X,s),y=ev(D->Y,s),w=ev(wd,s); d={std::max(x,0.),std::max(-x,0.),std::max(y,0.),std::max(-y,0.),std::max(w,0.),std::max(-w,0.)}; CC.push_back(c);DD.push_back(d); }
    double mn=9; std::map<std::tuple<int,double,int>,double> dummy; static std::vector<std::array<double,6>> far; far.clear(); for(size_t q=0;q<S.size();q++){ std::array<double,6> f; for(int z=0;z<6;z++) f[z]=DD[q][z]>0?Adir(op[L[q]][z]->k,op[L[q]][z]->th,2,S[q]):0; far.push_back(f); }
    for(double x:xs) for(double y:xs){ double m=std::min(x,y),v=R->cst.lo; double F=ev(R->F,std::min(x,1-1e-15)),Gy=ev(R->G,std::min(y,1-1e-15)),H=ev(R->F,std::min(m,1-1e-15))-ev(R->FH,std::min(m,1-1e-15)); v+=F+Gy-H; double pen=0; for(size_t q=0;q<S.size();q++) for(int z=0;z<6;z++) if(DD[q][z]>0){ double tt=z<2?x:z<4?y:m; if(z>=2&&z<4&&x>S[q]) continue; double A=tt>S[q]?far[q][z]:op[L[q]][z]->th*std::pow(tt/S[q],op[L[q]][z]->k); pen+=W[q]*DD[q][z]*CC[q][z]*A; } mn=std::min(mn,v-pen); }
    double gap=mn-lb; mingap=std::min(mingap,gap); maxgap=std::max(maxgap,gap); if(gap<0) below++;
    // real trees: rest at the vertex
    double mg=margin(*R,2e-4,300); for(int q=0;q<20;q++){ int b=(r.type=='P')+G()%4; if(b==0&&r.type=='R'&&G()%2) b=1; Prod*O=new Prod,*O2=new Prod; unit(*O); for(int z=0;z<b;z++){ int big=G()%4==0?25:8; mulBranch(*O2,*O,branch(rnd(1+G()%big))); std::swap(O,O2); }
        auto val=[&](const std::vector<std::string>&K){ Prod*A=new Prod,*B=new Prod; *A=*O; for(auto&s:K){ mulBranch(*B,*A,branch(s)); std::swap(A,B); } Branch*Z=new Branch; makeBranch(*A,*Z); double f=Z->f.lo; delete A;delete B;delete Z; return f; };
        double d=val(K); for(auto&[w,Q]:r.rhs) d-=w/1048576.0*val(Q); mintree=std::min(mintree,d-mg); trees++; delete O; delete O2; } }
  printf("points: smallest (pointwise minimum - rigorous bound) %.6f, largest %.6f, below 0: %d of 40\n",mingap,maxgap,below); printf("trees: %d tests, smallest f(T)-sum p f(T')-margin %.6f\n",trees,mintree);
  double rat[NF]; for(auto&x:rat) x=0; for(int it=0;it<4000;it++){ std::string s=it<128?standardArms()[it]:rnd(2+G()%30); if(it%5==4){ std::vector<std::string> k; int m=1+G()%12; std::string q=rnd(1+G()%6); for(int i=0;i<m;i++) k.push_back(q); s=join(k); } Prod*A=new Prod; prodOf(kids(s),*A); Branch*B=new Branch; makeBranch(*A,*B); Fn W=A->Y; axpy(W,-1,A->Z); Fn NV=A->X; axpy(NV,1,W); static Fn t; 
    for(double x:{0.003,0.02,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,0.97,0.995}) for(int f=0;f<NF;f++){ const Fn&w=NAMES[f].f=='c'?W:NAMES[f].f=='d'?A->X:NV; const Fn&I=NAMES[f].f=='d'?B->IA:B->IB; double v=ev(I,x)*NAMES[f].s; if(v<=0) continue; double q=0; for(int i=0;i<64;i++){ double z=(i+.5)/64; q+=std::pow(z,NAMES[f].k)*ev(w,z*x); } q*=x/64*T.val(f,x).lo; rat[f]=std::max(rat[f],v/q); } delete A; delete B; for(auto it2=BR.begin();it2!=BR.end();){ if(BR.size()>3000){ delete it2->second; it2=BR.erase(it2);} else ++it2; } }
  printf("Prop. 5, largest I/bound:"); for(int f=0;f<NF;f++) printf(" %c%c%d %.3f",NAMES[f].f,NAMES[f].s>0?'+':'-',NAMES[f].k,rat[f]); puts(""); }
