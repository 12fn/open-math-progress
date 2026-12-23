#include "my.cpp"
#include <cstring>
int main(int c,char**a){ // (3.7),(F1)
 const char* B[]={"1","1.3","2","2.7","5"}; 
 for(auto cc:B){ Q b=strtold(cc,0); Q g=(b==1)?expl(-1.0L):thr(b); 
  vector<Q> W={0.05L,0.2L,0.35L,g*(1-1e-3L),g*(1-1e-3L)*(1+1e-12L),g*(1-1e-8L),g-1e-20L,g+1e-20L,g+1.0001e-20L,g+1e-12L,g*(1+1e-6L),g*(1+1e-3L),0.5L*(g+1),0.5L*(g+1)+1e-15L,0.95L,0.999L,0.999L+1e-14L};
  sort(W.begin(),W.end()); Sol P; bool hp=false; Q worst=1e9L; Q wt=0,ww=0; long cnt=0,neg=0; double noise=0;
  for(Q w:W){ Sol S=full(b,w,14,20); // noise: second mesh
   Sol S2=full(b,w,14,27); Q top=min(S.U.size(),S2.U.size()); 
   Q pr=1; for(int i=1;i<3000;i++){Q t=top*i/3000; Q x=evalu(S,t),y=evalu(S2,t); noise=max(noise,(double)(fabsl(x-y)/(1+fabsl(x)))); if(x>pr)neg++; if(S.T>0&&fabsl(t-S.T)>1e-9L&&(x>0)!=(t<S.T))neg+=1000; if(S.T<0&&x<=0)neg+=1000; pr=x;}
   if((S.T>0)!=(w>g) && !(b==1&&fabsl(w-g)<2e-1L)) printf("  note b=%s w-g=%.2e T=%.4f by t=14\n",cc,(double)(w-g),(double)S.T);
   if(hp){ Q tp=min(P.U.size(),S.U.size()); if(P.T>0&&!(S.T>0&&S.T<P.T))neg+=1000;
     for(int i=1;i<6000;i++){ Q t=tp*i/6000; Q d=evalu(P,t)-evalu(S,t); Q m=d/(w-P.w); cnt++; Q tol=3e-31L*(1+fabsl(evalu(S,t)))/(w-P.w); if(m<=0&&tol<1e-4L*(1+fabsl(m)) )neg++; if(m<=0) {} if(m<worst){worst=m;wt=t;ww=w;} } }
   P=S;hp=true; }
  printf("b=%s g=%s: %ld comparisons, violations %ld, min (v_w-v_w')/(w'-w)=%.4g at t=%.3f w'=%.6f, mesh noise %.1e\n",cc,s(g,20),cnt,neg,(double)worst,(double)wt,(double)ww,noise); fflush(stdout);} 
}
