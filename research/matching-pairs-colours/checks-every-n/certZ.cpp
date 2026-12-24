// Z(m,x) > 0 on the window of n=m : Z = x sum_k (k+1) q^k E Phi_k(w), w=u*d, d = number of different ordinary colours among k right draws
#include "loc.h"
inline D Zlow(int m,I X){ I one(1.0),q=one-X,u=q/I((D)m); int K=(int)(45/X.lo())+3,J=std::min(m,K); std::vector<I> P(J+2),N(J+2),C1(J+3),C2(J+3),E1(J+3),E2(J+3),w(J+3),qw(J+3);
  for(int d=0;d<=J+1;d++){ w[d]=q*I((D)d)/I((D)m); C1[d]=pos(one-w[d]); C2[d]=pos(q*I((D)std::max(m-d,0))/I((D)m)); qw[d]=C2[d]; if(d>m){C1[d]=I(0.0);} E1[d]=one;E2[d]=one; }
  P[0]=one; I qk(1.0),S(0.0),drop(0.0); int lo=0;
  for(int k=0;k<K;k++){ int hi=std::min(k,J); I T(0.0);
    for(int d=lo;d<=hi;d++){ I dE1=E1[d]-E1[d+1],dE2=E2[d]-E2[d+1]; if(d==m){dE1=I(0.0);dE2=I(0.0);} // factor q-w=0
      I a=q*u*I((D)d); // q*w... kept simple below
      I xw=X+w[d], c1=w[d]*X-w[d]*w[d]-qw[d]*u, c2=w[d]*xw+qw[d]*u;
      I Ph=E1[d]*c1+qw[d]*w[d+1]*dE1+E2[d]*c2-qw[d]*(xw+u)*dE2; (void)a; T=T+P[d]*Ph; }
    S=S+I((D)(k+1))*qk*(T+drop*I(-8.0,8.0));
    for(int d=lo;d<=std::min(hi+1,J);d++){ I v(0.0); if(d<=hi) v=P[d]*I((D)d)/I((D)m); if(d>lo) v=v+P[d-1]*I((D)(m-d+1))/I((D)m); N[d]=v; }
    for(int d=lo;d<=std::min(hi+1,J);d++) P[d]=N[d];
    while(lo<std::min(k+1,J)&&P[lo].h<1e-15){ drop=drop+P[lo]; P[lo]=I(0.0); lo++; }
    qk=qk*q; for(int d=lo;d<=J+1;d++){E1[d]=E1[d]*C1[d];E2[d]=E2[d]*C2[d];} }
  // tail |Phi|<=8: sum_{k>=K}(k+1)q^k = q^K((K+1)/X + q/X^2)
  I tail=I(-8.0,8.0)*qk*(I((D)(K+1))/X+q/(X*X)); return (X*(S+tail)).lo(); }
struct Bx{D a,b;};
// usage: certZ m1 m2 step
int main(int c,char**v){ Up up; if(c!=4){fprintf(stderr,"usage: certZ m1 m2 step\n");return 2;} int a=arg(v[1]),b=arg(v[2]),st=arg(v[3]); long want=cases(a,b,st),done=0,failed=0;
 for(int n=a;n<=b;n+=st){ Loc L=localise(n,.01); std::vector<Bx> Q{{L.xl,L.xr}}; long nb=0; bool ok=true; D worst=1e9; while(!Q.empty()){ Bx z=Q.back();Q.pop_back(); nb++; D r=Zlow(n,I(z.a,z.b)); if(r>0){worst=std::min(worst,r);continue;} if(nb>100000||z.b-z.a<1e-9){ok=false;break;} D m=(z.a+z.b)/2; Q.push_back({z.a,m});Q.push_back({m,z.b}); }
  printf("%s m=%d win %.6f %.6f boxes=%ld worst*sqrt(m)=%.4f\n",ok?"OK":"FAIL",n,L.xl,L.xr,nb,worst*std::sqrt((D)n)); fflush(stdout); done++; failed+=!ok; }
 return finish("certZ",done,want,failed); }
