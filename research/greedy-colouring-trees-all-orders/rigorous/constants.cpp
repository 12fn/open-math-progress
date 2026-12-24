// Part 1. Rigorous check of (C), (D), (E) on whole cells, for t near 1 and for t near 0.
// usage: constants constants.txt [from to [largest N]]
#include "influence.hpp"
#include <cstring>
Tab T; static int NLIM=1024000; // largest number of quadrature nodes tried
static double psi_d(double th,double g){ double x=th*g; return x<1?std::max(0.0,(-std::log(x)-1)/g+th):0; }
static double Psi_d(int m,int p,double v,double t){ const int N=400; double s=0; for(int i=0;i<N;i++){ double u=(i+.5)/N,z=std::pow(u,1.0/m); double eta=t*(1-z)/(1-t); s+=psi_d(v*std::pow(z,p),std::log1p(eta)/eta);} return s/N; }
struct Cell{ double t; Iv g[NF]; double inv_hi[NF],minv_hi[NF]; Iv r[NF][NF]; bool small; };
static const int CK[5]={2,3,5,8,14};
static double worst[3]={9,9,9}; static long nchk=0; static int fails=0;
static std::vector<std::string> bad;
// returns rigorous lower bound of the slack
static double checkCE(const Cell&c,int i,int N,int m){
  char f=NAMES[i].f; int sg=NAMES[i].s,k=NAMES[i].k; int a=f=='c'?k+2:k+1; double e0=f=='c'?2:1;
  int j=idx('c',-sg,m); double r=c.r[j][i].hi;
  Iv lhs=(c.g[i]-Iv(e0))/Iv((double)a); double one=sg>0?c.inv_hi[i]:c.minv_hi[i];
  double v=((Iv((double)k)+c.g[i])/(Iv((double)m)*Iv(r))).lo;
  double P=Psi_up(m,a-m,v,grid(c.t,N));
  return (lhs-Iv(one)-Iv(r)*Iv(P)).lo; }
static double estCE(const Cell&c,int i,int m){ char f=NAMES[i].f; int sg=NAMES[i].s,k=NAMES[i].k; int a=f=='c'?k+2:k+1; double e0=f=='c'?2:1;
  int j=idx('c',-sg,m); double r=c.r[j][i].hi,g=c.g[i].lo; return (g-e0)/a-(sg>0?c.inv_hi[i]:c.minv_hi[i])-r*Psi_d(m,a-m,(k+g)/(m*r),c.t); }
static double checkD(const Cell&c,int i,int N,int m,int e,double z){
  int sg=NAMES[i].s,k=NAMES[i].k; int j=idx('d',-sg,m),l=NAMES[e].k; double r=c.r[j][i].hi,q=c.r[e][i].hi;
  Iv lhs=(c.g[i]-Iv(1.0))/Iv(k+1.0); Iv S=Iv((double)k)+c.g[i]; double one=sg>0?c.inv_hi[i]:c.minv_hi[i];
  const Grid&G=grid(c.t,N);
  Iv P1=Iv(r)*Iv(Psi_up(m,k+1-m,(Iv(z)*S/(Iv((double)m)*Iv(r))).lo,G)), P2=Iv(q)*Iv(Psi_up(l,k+1-l,((Iv(1.0)-Iv(z))*S/(Iv((double)l)*Iv(q))).lo,G));
  double a=(lhs-P1-P2).lo,b=(lhs-Iv(one)-P1-(Iv(1.0)-Iv(z))*S/Iv(k+1.0)).lo; return std::min(a,b); }
static double estD(const Cell&c,int i,int m,int e,double z){ int sg=NAMES[i].s,k=NAMES[i].k; int j=idx('d',-sg,m),l=NAMES[e].k; double r=c.r[j][i].hi,q=c.r[e][i].hi,g=c.g[i].lo,S=k+g,lhs=(g-1)/(k+1);
  double P1=r*Psi_d(m,k+1-m,z*S/(m*r),c.t),P2=q*Psi_d(l,k+1-l,(1-z)*S/(l*q),c.t); return std::min(lhs-P1-P2,lhs-(sg>0?c.inv_hi[i]:c.minv_hi[i])-P1-(1-z)*S/(k+1)); }
static void doCell(const Cell&c,const char*lab){
  for(int i=0;i<NF;i++){ char f=NAMES[i].f; int sg=NAMES[i].s,k=NAMES[i].k; double got=-9; nchk++; int fam=f=='c'?0:f=='d'?1:2; int N=0;
    if(f!='d'){ for(N=1000;N<=NLIM;N*=2){ for(int m:CK){ if(m>(f=='c'?k+2:k+1)) continue; if(N>1000&&estCE(c,i,m)<-0.02) continue; got=std::max(got,checkCE(c,i,N,m)); } if(got>0) break; } }
    else { double be=-9,bz=0; int bm=0,bl=0; for(int m=1;m<=std::min(2,k+1);m++) for(int e=0;e<NF;e++){ if(NAMES[e].f=='d'||NAMES[e].s!=sg||NAMES[e].k>k+1) continue;
        double lo=0.001,hi=0.999; for(int it=0;it<3;it++){ double b=-9,b0=0; for(int s=0;s<=12;s++){ double z=lo+(hi-lo)*s/12; double x=estD(c,i,m,e,z); if(x>b){b=x;b0=z;} } double w=(hi-lo)/12; lo=std::max(1e-3,b0-w); hi=std::min(0.999,b0+w); if(b>be){be=b;bz=b0;bm=m;bl=e;} } }
      for(N=1000;N<=NLIM;N*=2){ got=checkD(c,i,N,bm,bl,bz); if(got>0) break; } }
    if(f=='e'&&!(c.g[i].lo>=1)) got=-1;                          // (E) also needs w>=e, that is g>=1
    if(got<worst[fam]) worst[fam]=got;
    if(!(got>0)){ fails++; printf("NOT PROVED %s %c%c_%d slack %.3g\n",lab,f,sg>0?'+':'-',k,got); }
    if(N>=64000) printf("  %s %c%c_%d needed N=%d slack %.3g\n",lab,f,sg>0?'+':'-',k,N,got);
  } }
// For t=1-eps, eps<=eps0, c=kappa*eps, w=kappa(1-eps): with g>=L eps/(1-eps), L=log(1/eps), one has psi(v z^p,g)<=p log(z*/z)/g for z<z*=(vg)^(-1/p),
// so kappa' eps Psi_{m,p}(S/(m kappa' eps)) <= kappa' (p/m)/L (S L/(m kappa'))^(-m/p) if S L/(m kappa')>=1; for p=0 it is 0. Decreasing in L, so L=log(1/eps0) is the worst case.
int main(int argc,char**argv){ T.read(argv[1]); int from=argc>2?atoi(argv[2]):0,to=argc>3?atoi(argv[3]):T.n; if(argc>4) NLIM=atoi(argv[4]); 
  for(int n=from;n<to;n++){ Cell c; bool sm=n==T.n-1; c.small=sm; c.t=T.t[n];
    for(int i=0;i<NF;i++){ c.g[i]=sm?Iv(T.gamma):T.expo(n,i); c.inv_hi[i]=(Iv(1.0)/Iv(T.C[n][i])).hi; c.minv_hi[i]=sm?0:(-(Iv(1.0)/Iv(T.C[n+1][i]))).hi; }
    for(int i=0;i<NF;i++) for(int j=0;j<NF;j++){ Iv a=Iv(T.C[n][j])/Iv(T.C[n][i]); c.r[j][i]=sm?a:imax(a,Iv(T.C[n+1][j])/Iv(T.C[n+1][i])); }
    char lab[40]; snprintf(lab,40,"cell %d t=%.5f",n,c.t); doCell(c,lab); fflush(stdout); }
  if(from==0){ // t in (t_0,1): eps<=eps0
    Iv e0=Iv(1.0)-Iv(T.t[0]); Iv L=-ilog(e0); double w=9;
    auto ka=[&](int j){ return Iv(T.C[0][j])/e0; };
    auto term=[&](Iv kp,int m,int p,Iv S,bool&ok)->Iv{ // bound of kp*eps*Psi_{m,p}(S/(m kp eps)), S lower bound
      if(p<1){ ok=false; return Iv(0.0);} Iv vg=S*L/(Iv((double)m)*kp); if(vg.lo<1){ ok=false; return Iv(0.0);} 
      return kp*Iv((double)p)/Iv((double)m)/L*ipow(vg,-Iv((double)m)/Iv((double)p)); };
    for(int i=0;i<NF;i++){ char f=NAMES[i].f; int sg=NAMES[i].s,k=NAMES[i].k; double best=-9; Iv K=ka(i);
      if(f!='d'){ int a=f=='c'?k+2:k+1; Iv lhs=K*(Iv(1.0)-Iv(f=='c'?3.0:2.0)*e0)/Iv((double)a);
        for(int m:CK){ if(m>=a) continue; bool ok=true; Iv P=term(ka(idx('c',-sg,m)),m,a-m,K,ok); if(!ok) continue; best=std::max(best,(lhs-Iv((double)sg)-P).lo); } 
        if(f=='e'&&k==1){ // m<=2, only m=2, p=0: psi(v, g) <= log(1/(v g))/g while v g<1; g at z>=0 is >= L eps/(1-eps), v g>=S L/(m kp)>=1 -> 0
          Iv kp=ka(idx('c',-sg,2)); Iv vg=K*L/(Iv(2.0)*kp); if(vg.lo>=1) best=std::max(best,(lhs-Iv((double)sg)).lo); } }
      else { Iv lhs=K*(Iv(1.0)-Iv(2.0)*e0)/Iv(k+1.0);
        for(int m=1;m<=2;m++) for(int e=0;e<NF;e++){ int l=NAMES[e].k; if(NAMES[e].f=='d'||NAMES[e].s!=sg||l>k+1||m>k+1) continue;
          for(int q=1;q<40;q++){ Iv z(q/40.0),y=Iv(1.0)-z; bool ok=true; Iv P1,P2; Iv kd=ka(idx('d',-sg,m));
            auto t2=[&](Iv kp,int mm,Iv S)->Iv{ int p=k+1-mm; if(p>0) return term(kp,mm,p,S,ok); if((S*L/(Iv((double)mm)*kp)).lo<1) ok=false; return Iv(0.0); };
            P1=t2(kd,m,K*z); P2=t2(ka(e),l,K*y); if(!ok) continue;
            // (1-z)S/(k+1), S<=K(1+(k-1)eps)
            double b=std::min((lhs-P1-P2).lo,(lhs-Iv((double)sg)-P1-y*K*(Iv(1.0)+Iv(k-1.0)*e0)/Iv(k+1.0)).lo); best=std::max(best,b); } } }
      nchk++; w=std::min(w,best); if(!(best>0)){ fails++; printf("NOT PROVED t>t0 %c%c_%d %.3g\n",f,sg>0?'+':'-',k,best); } }
    printf("t in (t_0,1): smallest slack %.6f\n",w); }
  printf("cells %d..%d: %ld inequalities, %d not proved, smallest accepted lower bounds of slack C %.3g D %.3g E %.3g\n",from,to-1,nchk,fails,worst[0],worst[1],worst[2]); return fails!=0; }
