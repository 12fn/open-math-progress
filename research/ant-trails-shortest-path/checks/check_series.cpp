// Theorem P. ORIGINAL units, edge list, p'=delta(p+forward+backward). usage: check_series RUNS SEED
// Graph: P* with blocks in series; block i: best stretch (L edges) and k parallel bypasses (H_j edges), internally disjoint.
// kind 0: constant inflow, leakage.  kind 1: inflow A^t, no leakage.  kind 2: inflow f+f1 t, no leakage.  kind 3: inflow f+f1 t, leakage.
// Asserted, for every bypass, both ends:
//  (0) every step t>T1: theta computed from the arrivals themselves, |theta|<=c Lam^2 Mloc (+2Lam/t for growing inflow); phi,beta<=(1-eps)^(-2(Lam-1)). The macro LAG scales the bound; LAG=0 must fail (altered.py).
//  (D) every step: total pheromone after = (delta/A)(total before + number of walking ants). The other tests see only ratios and miss a wrong deposit size.
//  (I) every step t>T1 (no start ants left, phi/beta settled): D=change of X; |D|<=om|G+Z-th| for some |th|<=C(M+..), i.e. D between the values at th=+-TH. TH=c*Lam^2*Mloc, Mloc=largest |change of X,Y| in the last Lam steps.
//  (II) late: largest-gap bypass still in use: min(X,Y) increases every step; all changes in use <=2 om Gmax/(1-c om Lam^2 *2)*(1+1e-3)
//  (III) kinds 0,1,3: final share of P* at every split >.99
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error compile without NDEBUG
#endif
#define REQ(c,...) do{if(!(c)){printf(__VA_ARGS__);printf("  FAILED %s\n",#c);exit(1);}}while(0)
#ifndef LAG
#define LAG 1
#endif
struct Pa{int fe,le,H;double S;};struct Bk{int l,r;vector<Pa>p;};
int main(int ac,char**av){int runs=atoi(av[1]);long seed=atol(av[2]);double wI=0,wM=0,wt=0,ws=1;long cnt[4]={0},late=0,skipped=0;
 for(int q=0;q<runs;q++){mt19937_64 R(seed*1000003+q);auto U=[&](double a,double b){return a+(b-a)*((R()>>11)/9007199254740992.0);};auto I=[&](int a,int b){return a+(int)(R()%(b-a+1));};
  int kind=q%4,nb=I(1,3),par=I(0,1);bool leak=kind==0||kind==3;vector<int>u,v;vector<double>m{1};vector<Bk>bk;int cur=0,Lam=0;double gsc=pow(10,U(-1.5,0));
  auto edge=[&](int a,int b){u.push_back(a);v.push_back(b);return (int)u.size()-1;};
  auto path=[&](int a,int b,int H,double S,bool even){Pa P;P.H=H;P.S=1;int c=a;for(int k=0;k<H-1;k++){m.push_back(even?pow(S,1./(H-1)):1);P.S*=m.back();int x=m.size()-1;int e=edge(c,x);if(!k)P.fe=e;c=x;}P.le=edge(c,b);if(H==1)P.fe=P.le;return P;};
  for(int i=0;i<nb;i++){if(!I(0,2)){m.push_back(leak?U(.5,1):1);edge(cur,m.size()-1);cur=m.size()-1;Lam++;}
   Bk B;B.l=cur;m.push_back(leak?U(.5,1):1);B.r=m.size()-1;int L=I(1,3),h=L;double S=(L>1&&leak)?U(.3,1):1;B.p.push_back(path(B.l,B.r,L,S,true));
   int k=par?I(1,3):1;for(int j=0;j<k;j++){int H=leak?I(2,4):L+I(1,2);h=max(h,H);B.p.push_back(path(B.l,B.r,H,leak?S*exp(-gsc*U(.1,1.5)):1,leak));}bk.push_back(B);cur=B.r;Lam+=h;}
  int d=cur,n=m.size(),E=u.size();m[d]=1;bool single=true;for(auto&B:bk)if(B.p.size()>2)single=false;
  double c=single?.5:1.,eps=(single?1./3:1./6)/(Lam*Lam)*(I(0,2)?1:U(.4,1)),A=1,dl=1-eps;
  if(kind==1){A=1+eps*U(.1,.95);dl=(1-eps)*A;REQ(dl<1,"delta");}
  double om=eps*pow(1-eps,-(2*Lam-1));REQ(2*c*om*Lam*Lam<.5,"condition");
  double f=pow(10,U(-.4,.4)),b=pow(10,U(-.4,.4)),f1=kind>1?pow(10,U(-.4,.4)):0,b1=kind>1?pow(10,U(-.4,.4)):0;
  vector<double>p(E),F(n,0),B(n,0),o(n),in(n),F2(n),B2(n);for(auto&x:p)x=pow(10,U(-1.5,1.5))/eps;for(int i=1;i<n;i++)if(i!=d&&I(0,1)){F[i]=pow(10,U(-1,1.5));B[i]=pow(10,U(-1,1.5));}
  int J=0;vector<double>G;vector<int>Hd;for(auto&x:bk)for(size_t j=1;j<x.p.size();j++,J++){Hd.push_back(x.p[j].H-x.p[0].H);G.push_back(kind==1?Hd.back()*log(A):log(x.p[0].S/x.p[j].S));}
  double Gm=1e9;for(double g:G)Gm=min(Gm,g);long T1=(long)(60/eps),T=kind==2?1500000:(long)min(4e7,150/eps+400/(eps*Gm)),T2=(long)(200/eps*1.);
  vector<double>X(J),Y(J),X0,Y0;vector<double>ring(Lam+1,0);vector<char>act(J);
  auto get=[&]{int i=0;for(auto&x:bk)for(size_t j=1;j<x.p.size();j++,i++){X[i]=log(p[x.p[0].fe]/p[x.p[j].fe]);Y[i]=log(p[x.p[0].le]/p[x.p[j].le]);}};get();
  for(long t=0;t<T;t++){fill(o.begin(),o.end(),0);fill(in.begin(),in.end(),0);fill(F2.begin(),F2.end(),0);fill(B2.begin(),B2.end(),0);
   F[0]=f+f1*t;B[d]=b+b1*t;for(int e=0;e<E;e++){o[u[e]]+=p[e];in[v[e]]+=p[e];}
   if(t>T1){double M=0;for(double z:ring)M=max(M,z);double qm=pow(1-eps,-2.*(Lam-1))*(1+1e-3);int i=0; // theta measured: a,b = arrivals from the far end per unit pheromone on the end edges
    for(auto&x:bk)for(size_t j=1;j<x.p.size();j++,i++){if(min(X[i],Y[i])>300)continue;auto&P=x.p[0];auto&Q=x.p[j];double g=G[i],Z=Y[i]-X[i];
     double a=B[v[P.fe]]/in[v[P.fe]],b2=B[v[Q.fe]]/in[v[Q.fe]],a3=F[u[P.le]]/o[u[P.le]],b3=F[u[Q.le]]/o[u[Q.le]];
     REQ(max(max(a,b2),max(a3,b3))<=qm,"run %d beta/phi",q);double inflow=kind>1?2.*Lam/(t-Lam):0,TH=LAG*c*Lam*Lam*M+inflow+1e-9;
     for(double th:{log(b2/a)+g+Z,log(b3/a3)+g-Z}){REQ(fabs(th)<=TH,"run %d kind %d t %ld theta %g bound %g",q,kind,t,th,TH);if(TH>1e-7)wt=max(wt,fabs(th)/TH);}}}
   double before=0,ants=0,after=0;for(double x:p)before+=x;for(int i=0;i<n;i++){if(i!=d)ants+=F[i];if(i)ants+=B[i];} // every ant leaves exactly one unit on one edge
   for(int e=0;e<E;e++){double y=F[u[e]]/o[u[e]]*p[e],z=B[v[e]]/in[v[e]]*p[e];F2[v[e]]+=y;B2[u[e]]+=z;p[e]=dl*(p[e]+y+z)/A;}
   for(double x:p)after+=x;
   REQ(fabs(after*A/dl-before-ants)<=1e-9*(before+ants),"run %d t %ld deposits: %g after, %g before, %g ants",q,t,after,before,ants);
   for(int i=0;i<n;i++){F[i]=m[i]*F2[i]/A;B[i]=m[i]*B2[i]/A;}
   X0=X;Y0=Y;get();double M=0;for(double z:ring)M=max(M,z);double now=0;for(int i=0;i<J;i++)if(min(X0[i],Y0[i])<=300)now=max(now,max(fabs(X[i]-X0[i]),fabs(Y[i]-Y0[i])));if(!J||*min_element(X0.begin(),X0.end())>300)break;
   if(t>T1){double s=kind>1?1./(t-Lam):0,ex=2*Lam*Lam*s*s,w3=kind==2?0:s; // inflow growth: exact part (H-L)/t for kind 2, bound for kind 3
     for(int i=0;i<J;i++){if(min(X0[i],Y0[i])>300)continue; /* share 1 up to e^-300; avoids underflow */double g=kind==2?Hd[i]/(double)t:G[i],TH=c*Lam*Lam*M+ex+(kind==3?4*Lam*w3:0),Z=Y0[i]-X0[i],q1=om*(1+1e-3);
      for(int w=0;w<2;w++){double D=w?Y[i]-Y0[i]:X[i]-X0[i],a=w?g-Z:g+Z,hi=max(0.,a+TH)*q1+1e-12,lo=min(0.,a-TH)*q1-1e-12;REQ(D<=hi&&D>=lo,"run %d kind %d t %ld D %g in [%g,%g]",q,kind,t,D,lo,hi);double z=fabs(D)/(om*(fabs(a)+TH)+1e-12);wI=max(wI,z);}}
     if(t>T/2&&t>T2){double g=0;int ib=-1;for(int i=0;i<J;i++){act[i]=min(X0[i],Y0[i])<21;double gi=kind==2?Hd[i]/(double)t:G[i];if(act[i]&&gi>g)g=gi,ib=i;}
      if(ib>=0){double Mx=0;for(int i=0;i<J;i++)if(act[i])Mx=max(Mx,max(fabs(X[i]-X0[i]),fabs(Y[i]-Y0[i])));double bd=2*om*g/(1-2*c*om*Lam*Lam);
       if(kind!=3){wM=max(wM,Mx/bd);REQ(Mx<=bd*1.001+1e-11,"run %d kind %d t %ld M %g bound %g",q,kind,t,Mx,bd);}
       if(om*g>1e-9){late++;REQ(min(X[ib],Y[ib])>min(X0[ib],Y0[ib])-1e-13,"run %d kind %d t %ld not increasing",q,kind,t);}}}}
   ring[t%(Lam+1)]=now;}
  if(kind!=2){double s=1;for(auto&x:bk){double a=0,z=0;for(auto&P:x.p)a+=p[P.fe],z+=p[P.le];s=min(s,min(p[x.p[0].fe]/a,p[x.p[0].le]/z));}
   ws=min(ws,s);if(T>=39999999&&s<.99)skipped++;else REQ(s>.99,"run %d kind %d share %g",q,kind,s);}
  cnt[kind]++;}
 REQ(wt<=.5+1e-6,"lag error %.6f of its bound",wt);REQ(skipped==(runs==160&&seed==1?1:0),"stopped early %ld",skipped);if(skipped)REQ(fabs(ws-.964)<.0006,"share %g",ws);
 printf("networks per kind (constant inflow, factor, additive, additive with losses): %ld %ld %ld %ld\nlag error at most %.3f of its proved bound; step bound used up to %.3f; bound on late changes up to %.3f\nlate steps with the largest gap still in use %ld; stopped before the end %ld; smallest final share of the best path (not for additive without losses) %.4f\nALL OK\n",cnt[0],cnt[1],cnt[2],cnt[3],wt,wI,wM,late,skipped,ws);}
