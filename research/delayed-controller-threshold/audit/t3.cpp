#include "my.cpp"
int main(){ // (3.9), q order, log-concavity, regimes, P
 const char* B[]={"1.2","1.2001","1.5","2","2.000001","2.7","5","6"}; Sol P; bool hp=false;
 for(auto cc:B){ Q b=strtold(cc,0); Q g=thr(b); Sol S=solve(b,g,9,40,-1); long bad=0,cnt=0; Q tmax=0; Q minr=1e9L; Q qp=0,badlc=0; 
  for(int i=1;i<9*400;i++){ Q t=(Q)i/400; Q v=evalu(S,t); if(v<1e-22L)break; tmax=t; Q q=g*powl(evalu(S,t-1),b)/v; if(q<=qp*(1-1e-9L))badlc++; qp=q; if(t>1){Q q1=g*powl(evalu(S,t-2),b)/evalu(S,t-1); if(q<b*q1*(1-1e-9L))badlc++;}
   if(hp){ Q u=evalu(P,t); if(u<1e-22L)continue; Q qo=P.w*powl(evalu(P,t-1),P.b)/u; cnt++; if(!(u>v)||!(q>qo))bad++; Q r=(u-v)/(b-P.b)/v; if(r<minr)minr=r; } }
  printf("b=%s g=%s threshold curve to t=%.2f: log-concavity/q>=b q(t-1) violations %d; (3.9)+q order vs previous b: %ld points, bad %ld, min rel diff/(db)=%.3g\n",cc,s(g,22),(double)tmax,(int)badlc,cnt,bad,hp?(double)minr:0.); fflush(stdout); P=S;hp=true;
  if(b>=1.5L) for(int k=0;k<4;k++){ Q x=(Q)(1+4*k)/16-0.0L; if(k==0)x=3.0L/16; printf("   P(%.4f):",(double)x); for(int n=0;n<9;n++){Q v=evalu(S,n+x); if(v<1e-22L)break; printf(" %.5f",(double)(-logl(v)/powl(b,n+x)));} puts("");} }
 // algebraic
 for(auto cc:{"1.5","2","5"}){ Q b=strtold(cc,0),g=thr(b); for(Q f:{0.5L,0.99L}){ Q w=f*g; Sol S=solve(b,w,400,4,-1); printf("algebraic b=%s w=%.2f g:",cc,(double)f); for(int n:{49,99,199,399}){Q c=S.end[n]*powl((b-1)*w*(n+1),1/(b-1)); printf(" %.5f",(double)c);} puts(""); fflush(stdout);} }
 // extension: crossing time and sensitivity
 for(auto cc:{"1.5","2","5"}){ Q b=strtold(cc,0),g=thr(b); printf("ext b=%s:",cc); for(Q d:{1e-4L,1e-8L,1e-12L,1e-16L,1e-20L}){ Sol S=full(b,g+d,20,24); Sol G=solve(b,g,20,24,-1); Q vg=evalu(G,S.T); printf(" [d=%.0e T=%.4f v_g(T)/d=%.5f log_b log(1/d)-T=%.4f]",(double)d,(double)S.T,(double)(vg/d),(double)(logl(-logl(d))/logl(b)-S.T)); } puts(""); fflush(stdout);} }
