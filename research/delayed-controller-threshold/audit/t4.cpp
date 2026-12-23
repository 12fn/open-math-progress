#include "my.cpp"
int main(){ Q b=6,g=thr(b); Sol S=solve(b,g,4,40,-1); auto q=[&](Q t){return g*powl(evalu(S,t-1),b)/evalu(S,t);}; Q s1=1/(b-1),s2=b/((b-1)*(b-1)),lb=logl(b),c=logl(2/g);
 Q T=2.1875L,f=-logl(evalu(S,T)); printf("P(.1875)>=%.8f\n",(double)(powl(b,-T)*(f+s1*logl(q(T)/g)+s2*lb))); 
 T=2.8125L; f=-logl(evalu(S,T)); Q f3=0; printf("f(2.8125)=%.6f v=%.3e  P(.8125)<=%.8f\n",(double)f,(double)evalu(S,T),(double)(powl(b,-T)*(f+s1*(2*lb+logl((f+c/(b-1))/g))+s2*2*lb)));
 for(const char*cc:{"1.5","2","5"}){ b=strtold(cc,0); g=thr(b); Q w=0.99L*g; S=solve(b,w,400,4,-1); printf("b=%s w=.99g slope of v^(1-b)/((b-1)w) at t=50,200,400:",cc); for(int t:{50,200,400}) printf(" %.8f",(double)((powl(S.end[t-1],1-b)-powl(S.end[t-2],1-b))/((b-1)*w))); puts(""); }
 // Theorem 7 at w* : v(3)/e lower bound, upper bound; Theorem 7 lower bound for ratio
 for(const char*cc:{"2","2.25","3","4.5","6"}){ b=strtold(cc,0); Q B=b+1,N=B*B-B+1,e=powl(B,-B-2),w=b/B-e; S=solve(b,w,6,30,-1); Q E=expl(1.0L); Q r=(b/B-thr(b))/e;
  printf("b=%s v3/e=%.6f lower %.6f (>=1/2N %.6f) v4/e=%.6f >1/6N %.6f v5>0 %d ; ratio=%.6f lower %.6f\n",cc,(double)(S.end[2]/e),(double)(1/N-powl(B,1-B)/b-E*powl(B,1-2*B)),(double)(1/(2*N)),(double)(S.end[3]/e),(double)(1/(6*N)),(int)(S.end[4]>0),(double)r,(double)(1-1/N-3*powl(B,1-B))); } }
