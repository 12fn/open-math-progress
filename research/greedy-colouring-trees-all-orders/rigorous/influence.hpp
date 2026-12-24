// The 22 functions of Proposition 5, read as exact data: values C_n at nodes t_0>t_1>..., log-log linear
// in between, kappa*(1-t) with kappa=C_0/(1-t_0) for t>t_0, exponent gamma below the last node.
#pragma once
#include "interval.hpp"
#include <vector>
#include <string>
#include <map>
struct Name{ char f; int s; int k; };           // family c,d,e ; sign ; exponent
static const int NF=22;
static const Name NAMES[NF]={{'c',1,2},{'c',1,3},{'c',1,5},{'c',1,8},{'c',1,14},{'c',-1,2},{'c',-1,3},{'c',-1,5},{'c',-1,8},{'c',-1,14},
 {'d',1,1},{'d',1,2},{'d',-1,1},{'d',-1,2},{'e',1,1},{'e',1,2},{'e',1,4},{'e',1,7},{'e',-1,1},{'e',-1,2},{'e',-1,4},{'e',-1,7}};
static int idx(char f,int s,int k){ for(int i=0;i<NF;i++) if(NAMES[i].f==f&&NAMES[i].s==s&&NAMES[i].k==k) return i; return -1; }
struct Tab{ int n; double gamma; std::vector<double> t; std::vector<std::vector<double>> C;
  void read(const char*fn){ FILE*f=fopen(fn,"r"); if(!f) abort(); int m; char b[64]; if(fscanf(f,"%d %d %63s",&n,&m,b)!=3||m!=NF) abort(); gamma=strtod(b,0);
    for(int i=0;i<n;i++){ if(fscanf(f,"%63s",b)!=1) abort(); t.push_back(strtod(b,0)); std::vector<double> r; for(int j=0;j<NF;j++){ if(fscanf(f,"%63s",b)!=1) abort(); r.push_back(strtod(b,0)); } C.push_back(r);} fclose(f);
    for(int i=0;i<n;i++){ if(!(t[i]>0&&t[i]<1)||(i&&!(t[i]<t[i-1]))) abort(); for(int j=0;j<NF;j++) if(!(C[i][j]>0)||(i&&!(C[i][j]>=C[i-1][j]))){ printf("function %d not decreasing\n",j); abort(); } } }
  Iv expo(int cell,int j)const{ return ilog(Iv(C[cell+1][j])/Iv(C[cell][j]))/ilog(Iv(t[cell])/Iv(t[cell+1])); } // cell n: [t_{n+1},t_n]
  Iv val(int j,double s)const{ // value at the point s
    if(s>=t[0]) return Iv(C[0][j])*((Iv(1.0)-Iv(s))/(Iv(1.0)-Iv(t[0])));
    if(s<=t[n-1]) return Iv(C[n-1][j])*ipow(Iv(t[n-1])/Iv(s),Iv(gamma));
    int a=0; while(t[a+1]>s) a++; 
    return Iv(C[a][j])*ipow(Iv(t[a])/Iv(s),expo(a,j)); }
};
static inline Iv gfun(Iv eta){ return ln1p(eta)/eta; }          // log(1+eta)/eta, eta>0
static inline double psi_up(double th,double glo){              // upper bound of psi for theta>=th, g>=glo
  Iv x=Iv(th)*Iv(glo); if(x.lo>=1) return 0; double v=((-ilog(x)-Iv(1.0))/Iv(glo)+Iv(th)).hi; return v>0?v:0; }
// ---- quadrature: Psi_{m,p}(v,t) = int_0^1 psi(v u^{p/m}, t(1-z)/(1-t)) du, u=z^m; the integrand decreases in z.
// nodes z_i, i=0..N ; weights z_{i+1}^m - z_i^m. First cell [0,z_1] by the closed form.
struct Grid{ int N; std::vector<double> z,g; };         // g[i]: lower bound of g at z_i (g increases with z)
static Grid mk(double t,int N){ Grid G; G.N=N; G.z.resize(N+1); G.g.resize(N+1);
  for(int i=0;i<=N;i++){ double x=(double)i/N; G.z[i]=i==N?1.0:x*x*(1.5-0.5*x); 
    if(i==N) G.g[i]=1; else { Iv eta=Iv(t)*(Iv(1.0)-Iv(G.z[i]))/(Iv(1.0)-Iv(t)); G.g[i]=gfun(Iv(eta.hi)).lo; } }
  return G; }
static std::map<std::pair<int,int>,Grid> cache; static double curT=-1;
static const Grid& grid(double t,int N){ if(t!=curT){ cache.clear(); curT=t; } auto k=std::make_pair(0,N); auto it=cache.find(k); if(it==cache.end()) it=cache.emplace(k,mk(t,N)).first; return it->second; }
static double Psi_up(int m,int p,double v,const Grid&G){  // upper bound, v = lower bound of the argument
  double s=0; Iv sum(0.0); Iv zm0;
  for(int i=0;i<G.N;i++){
    Iv zi(G.z[i]),zn(G.z[i+1]); Iv zm1=ipown(zn,m);
    double c;
    if(i==0){ if(p==0) c=psi_up(v,G.g[0]);
      else { // psi(v z^p,g) <= max(0,(-log(v g)-1 - p log z)/g + v z^p) ; -log z has mean 1/m - log z1
        // the bracket h=(-log(x)-1)/g+x/g>=0 for all x>0, so no cut is needed
        Iv g(G.g[0]); Iv ml=Iv(1.0)/Iv((double)m)-ilog(zn);
        c=((-ilog(Iv(v)*g)-Iv(1.0)+Iv((double)p)*ml)/g+Iv(v)*ipown(zn,p)).hi; } }
    else c=psi_up((Iv(v)*ipown(zi,p)).lo,G.g[i]);
    sum=sum+Iv(c)*(zm1-zm0); zm0=zm1; if(c==0) break; }
  return sum.hi; }
