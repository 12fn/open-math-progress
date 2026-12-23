// referee's DP: V_n directly from V_n' = lam1 max(p1-V_n+V_{n-1},0)+lam2 max(p2-V_n+V_{n-1},0); Taylor series, MPFR.
// usage: ref_dp lam1 lam2 p1 p2 N bits -> lines "T n value"; "Q m Q+ Q-" at t=T_m
#include <mpfr.h>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std; typedef mpfr_t M; const mpfr_rnd_t R=MPFR_RNDN;
struct X{mpfr_t v; X(){mpfr_init(v);mpfr_set_zero(v,1);} X(const X&)=delete; ~X(){mpfr_clear(v);} };
int main(int c,char**a){
 int N=atoi(a[5]); int bits=atoi(a[6]); int mmax= c>7?atoi(a[7]):N; mpfr_set_default_prec(bits);
 X l1,l2,p1,p2; mpfr_set_str(l1.v,a[1],10,R);mpfr_set_str(l2.v,a[2],10,R);mpfr_set_str(p1.v,a[3],10,R);mpfr_set_str(p2.v,a[4],10,R);
 double L=atof(a[1])+atof(a[2]), del=log(L/atof(a[1]))/atof(a[2]);
 double h0=min(del*0.5,1.0/L); 
 int K=5; {double lg=0; for(K=1;;K++){lg+=log2(2*L*h0*1.0/K); if(K>10&&lg<-bits) break;} K+=5;}
 fprintf(stderr,"h0 %g K %d\n",h0,K);
 vector<X> V(N+1); vector<X> W((size_t)(N+1)*(K+1)); auto w=[&](int n,int k)->M&{return W[(size_t)n*(K+1)+k].v;};
 X t,h,s,g,r1,r2,e,val,der,tmp; int m=0; mpfr_set_zero(t.v,1);
 while(m<mmax){
  // high fare accept check and Taylor coefs
  for(int n=1;n<=N;n++){
   mpfr_set(w(n,0),V[n].v,R);
   for(int k=0;k<K;k++){
     mpfr_sub(s.v,w(n-1,k),w(n,k),R);
     if(k==0){mpfr_add(r1.v,p1.v,s.v,R); if(mpfr_sgn(r1.v)<=0){puts("HIGH FARE REFUSED");return 1;} mpfr_mul(r1.v,r1.v,l1.v,R);} else mpfr_mul(r1.v,s.v,l1.v,R);
     if(n>m){ if(k==0) mpfr_add(r2.v,p2.v,s.v,R); else mpfr_set(r2.v,s.v,R); mpfr_mul(r2.v,r2.v,l2.v,R); mpfr_add(r1.v,r1.v,r2.v,R);}
     mpfr_div_ui(w(n,k+1),r1.v,k+1,R);
   }}
  // crossing test for unit m+1 : G(h)=p2 - V_{m+1}+V_m
  auto G=[&](M&x,M&out,M&d){ mpfr_set_zero(out,1);mpfr_set_zero(d,1); for(int k=K;k>=0;k--){ mpfr_mul(d,d,x,R);mpfr_add(d,d,out,R); mpfr_mul(out,out,x,R); mpfr_sub(tmp.v,w(m,k),w(m+1,k),R); if(k==0)mpfr_add(tmp.v,tmp.v,p2.v,R); mpfr_add(out,out,tmp.v,R);} };
  mpfr_set_d(h.v,h0,R); G(h.v,val.v,der.v); bool cross=false;
  if(mpfr_sgn(val.v)<=0){ cross=true; // Newton safeguarded by bisection
    X lo,hi,nx; mpfr_set_zero(lo.v,1); mpfr_set(hi.v,h.v,R);
    for(int it=0;it<400;it++){ 
      if(mpfr_sgn(val.v)>0) mpfr_set(lo.v,h.v,R); else mpfr_set(hi.v,h.v,R);
      mpfr_div(e.v,val.v,der.v,R); mpfr_sub(nx.v,h.v,e.v,R);
      if(mpfr_cmp(nx.v,lo.v)<0||mpfr_cmp(nx.v,hi.v)>0){mpfr_add(nx.v,lo.v,hi.v,R);mpfr_div_ui(nx.v,nx.v,2,R);}
      mpfr_sub(e.v,nx.v,h.v,R); mpfr_set(h.v,nx.v,R); G(h.v,val.v,der.v);
      if(mpfr_zero_p(e.v)|| mpfr_get_exp(e.v)<-(bits*3)/5) break; } }
  for(int n=1;n<=N;n++){ mpfr_set(s.v,w(n,K),R); for(int k=K-1;k>=0;k--){mpfr_mul(s.v,s.v,h.v,R);mpfr_add(s.v,s.v,w(n,k),R);} mpfr_set(V[n].v,s.v,R);}
  mpfr_add(t.v,t.v,h.v,R);
  if(cross){ m++; mpfr_printf("T %d %.40Rf\n",m,t.v);
   // concavity: marginal values decreasing in n (strict), checked at every crossing for n<=min(N,2m+20)
   mpfr_set(r1.v,V[1].v,R); for(int n=2;n<=min(N,2*m+20);n++){mpfr_sub(r2.v,V[n].v,V[n-1].v,R); mpfr_sub(e.v,r2.v,r1.v,R); if(mpfr_sgn(e.v)>0&&mpfr_get_exp(e.v)>60-bits){printf("NOT CONCAVE m=%d n=%d\n",m,n);return 1;} mpfr_set(r1.v,r2.v,R);}
   if(m%50==0||m==mmax|| (m>=25&&(m&(m-1))==0)){ // moments
     long double A=1.0L/ (logl(L/strtold(a[1],0))/strtold(a[2],0)); 
     X aa,x,y,lx,ly,at,Qp,Qm,ex,u; mpfr_add(aa.v,l1.v,l2.v,R); mpfr_div(y.v,aa.v,l1.v,R); mpfr_log(y.v,y.v,R); mpfr_div(y.v,l2.v,y.v,R); // a
     mpfr_set(at.v,y.v,R); mpfr_div(x.v,l1.v,at.v,R); mpfr_div(y.v,aa.v,at.v,R); mpfr_mul(at.v,at.v,t.v,R); mpfr_log(lx.v,x.v,R); mpfr_log(ly.v,y.v,R);
     for(int n=0;n<=N;n++){ if(n==m)continue; if(n==0) mpfr_sub(u.v,p2.v,p1.v,R); else {mpfr_sub(u.v,V[n-1].v,V[n].v,R);mpfr_add(u.v,u.v,p2.v,R);} 
       bool pos=n>m; if((mpfr_sgn(u.v)>0)!=pos){printf("SIGN m=%d n=%d\n",m,n);return 1;}
       mpfr_mul_ui(ex.v,pos?ly.v:lx.v,n,R); mpfr_ui_sub(e.v,1,pos?y.v:x.v,R); mpfr_mul(e.v,e.v,at.v,R); mpfr_add(ex.v,ex.v,e.v,R); mpfr_neg(ex.v,ex.v,R); mpfr_exp(ex.v,ex.v,R);
       mpfr_mul(ex.v,ex.v,u.v,R); mpfr_ui_sub(e.v,n,at.v,R); mpfr_mul(ex.v,ex.v,e.v,R); if(pos)mpfr_add(Qp.v,Qp.v,ex.v,R); else mpfr_add(Qm.v,Qm.v,ex.v,R);
       if(n==N) mpfr_printf("LAST %d %.5Re\n",m,ex.v); }
     mpfr_printf("Q %d %.18Rf %.18Rf\n",m,Qp.v,Qm.v); (void)A; }
   fflush(stdout);
  } }
}
