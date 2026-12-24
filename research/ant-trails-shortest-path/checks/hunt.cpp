// Steps equations (1)-(5) directly on random digraphs. mode: const | add | mult
// Pheromone is never allowed to fall below 1e-280, so a share that small is set by this floor and is not a result.
// usage: hunt mode seed runs T0 stages gapmax lenmax dmin dmax
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <string>
#include <algorithm>
#include <array>
using namespace std; typedef double D;
mt19937_64 rg; D U(D a,D b){return a+(b-a)*(rg()>>11)*(1.0/9007199254740992.0);} int I(int a,int b){return a+rg()%(b-a+1);}
struct Gr{int n;vector<int>u,v;vector<D>m;};
int main(int c,char**a){
 string mode=a[1]; long seed=atol(a[2]);int runs=atoi(a[3]);long T0=atol(a[4]);int stages=atoi(a[5]);D gapmax=atof(a[6]);int lenmax=atoi(a[7]);D dmin=atof(a[8]),dmax=atof(a[9]);
 long conv=0,ex=0,un=0; vector<long> st(stages,0); long cyc=0;
 for(int r=getenv("ONLY")?atoi(getenv("ONLY")):0;r<(getenv("ONLY")?atoi(getenv("ONLY"))+1:runs);r++){ rg.seed(seed*1000003+r);
  int n0,s,d; Gr g; vector<int> best; D sb=0,s2=0; bool hascyc=false;
  while(true){ g=Gr(); n0=I(4,8);s=0;d=n0-1; D pr=U(.25,.7); bool dag=rg()%3==0; if(getenv("DAG")) dag=true;
   vector<D> m(n0,1.0); for(int i=1;i<n0-1;i++) m[i]= mode=="const"? (rg()%4==0?1.0:U(.3,.99)):1.0;
   vector<array<int,3>> E; for(int i=0;i<n0;i++)for(int j=0;j<n0;j++) if(i!=j&&j!=s&&i!=d&&(!dag||i<j)&&U(0,1)<pr) E.push_back({i,j,rg()%2?1:I(1,lenmax)});
   // enumerate simple paths; value = survival (const) or length (else)
   vector<vector<int>> ps;vector<D> val; vector<int> cur;vector<char> seen(n0,0);
   auto go=[&](auto&&self,int x,D sv,int len)->void{ if(x==d){ps.push_back(cur);val.push_back(mode=="const"?sv:-(D)len);return;} seen[x]=1; for(int e=0;e<(int)E.size();e++) if(E[e][0]==x&&!seen[E[e][1]]){cur.push_back(e);int w=E[e][1];self(self,w,sv*m[w],len+E[e][2]);cur.pop_back();} seen[x]=0;};
   go(go,s,1,0); if(ps.size()<2) continue;
   int b=max_element(val.begin(),val.end())-val.begin(); D v2=-1e9; for(int i=0;i<(int)ps.size();i++) if(i!=b) v2=max(v2,val[i]);
   if(mode=="const"? v2>gapmax*val[b] : v2>=val[b]) continue;
   // skip lossless cycles in const mode: Kahn on lossless interior vertices
   { vector<char> L(n0,0); for(int i=1;i<n0-1;i++) L[i]=(m[i]==1); bool ch=true; while(ch){ch=false; for(int i=0;i<n0;i++) if(L[i]){bool in=false; for(auto&e:E) if(e[1]==i&&L[e[0]]) in=true; if(!in){L[i]=0;ch=true;}}} bool any=false; for(char x:L) any|=x; if(any&&mode=="const"&&!getenv("LLC")) continue; if(!any&&getenv("LLC")) continue; hascyc=any;}
   sb=val[b];s2=v2; g.n=n0;g.m=m; vector<char> onb(E.size(),0); for(int e:ps[b]) onb[e]=1;
   for(int e=0;e<(int)E.size();e++){ int x=E[e][0]; for(int q=0;q<E[e][2];q++){ int y=E[e][1]; if(q<E[e][2]-1){y=g.n++;g.m.push_back(1.0);} if(onb[e]) best.push_back(g.u.size()); g.u.push_back(x);g.v.push_back(y);x=y;} }
   break; }
  int M=g.u.size(),n=g.n; D ld=U(log(dmin),log(dmax)); D del=exp(ld); if(rg()%2) del=U(dmin,dmax);
  D f0=exp(U(-2,2)),b0=exp(U(-2,2)),al=exp(U(-3,2)); D A= mode=="mult"?1+exp(U(-4,1)):1;
  D sp=U(0,8); vector<D>p(M),F(n,0),B(n,0),ff(M),bb(M),o(n),in(n),F2(n),B2(n); for(auto&x:p)x=exp(U(-sp,sp)); if(rg()%2) for(int e:best) p[e]*=exp(-U(0,12));
  D pu=rg()%3==0?100:1; for(int i=1;i<n-0;i++) if(i!=d){F[i]=U(0,pu);B[i]=U(0,pu);}
  {vector<char> ho(n,0),hi(n,0); for(int e=0;e<M;e++){ho[g.u[e]]=1;hi[g.v[e]]=1;} for(int i=0;i<n;i++){if(!ho[i])F[i]=0;if(!hi[i])B[i]=0;}}
  if(getenv("DUMP")){printf("G %d %d %d %d %.17g %.17g %.17g %.17g %.17g\n",n,M,s,d,del,f0,b0,al,A);for(int e=0;e<M;e++)printf("%d %d %.17g %d\n",g.u[e],g.v[e],p[e],(int)count(best.begin(),best.end(),e));for(int i=0;i<n;i++)printf("%.17g %.17g %.17g\n",g.m[i],F[i],B[i]);}
  D pd=del/A, ml=1/A; long t=0; bool ok=false; D ms=0,osc=0; vector<D> tr;
  for(int sg=0;sg<stages&&!ok;sg++){ long T=T0; for(int i=0;i<sg;i++)T*=10; D lo=1,hi=0;
   for(;t<T;t++){ if(mode=="add"){F[s]=f0+al*t;B[d]=b0+al*t;} else{F[s]=f0;B[d]=b0;}
    fill(o.begin(),o.end(),0);fill(in.begin(),in.end(),0);fill(F2.begin(),F2.end(),0);fill(B2.begin(),B2.end(),0);
    for(int e=0;e<M;e++){o[g.u[e]]+=p[e];in[g.v[e]]+=p[e];}
    if(t>=T-1||t>=T-T/10){ms=1;for(int e:best)ms=min(ms,min(p[e]/o[g.u[e]],p[e]/in[g.v[e]]));lo=min(lo,ms);hi=max(hi,ms);}
    for(int e=0;e<M;e++){int x=g.u[e],y=g.v[e]; D q=F[x]*p[e]/o[x],w=B[y]*p[e]/in[y]; F2[y]+=q;B2[x]+=w; p[e]=pd*(p[e]+q+w); if(p[e]<1e-280)p[e]=1e-280;}
    for(int i=0;i<n;i++){F[i]=F2[i]*g.m[i]*ml;B[i]=B2[i]*g.m[i]*ml;}
   }
   tr.push_back(ms); osc=hi-lo; if(lo>.999){ok=true;st[sg]++;}
  }
  if(getenv("DUMP"))printf("R %ld %.17g\n",t,ms);
  if(getenv("SHOW")){fill(o.begin(),o.end(),0);fill(in.begin(),in.end(),0);for(int e=0;e<M;e++){o[g.u[e]]+=p[e];in[g.v[e]]+=p[e];} for(int e=0;e<M;e++){int x=g.u[e],y=g.v[e];D k=(1-del)/del;printf("  %d->%d %s p=%.3e out=%.3e in=%.3e phi=%.6f beta=%.6f sum-1=%.3e\n",x,y,count(best.begin(),best.end(),e)?"*":" ",p[e],p[e]/o[x],p[e]/in[y],F[x]/o[x]/k,B[y]/in[y]/k,(F[x]/o[x]+B[y]/in[y])/k-1);}}
  conv+=ok; cyc+=hascyc; for(size_t q=1;q<tr.size();q++) if(tr[q]<tr[q-1]&&tr[q-1]<.999) printf("DROP cyc=%d r=%d stage %d %.6g -> %.6g\n",(int)hascyc,r,(int)q,tr[q-1],tr[q]);
  if(!ok){un++; printf("UN r=%d n=%d M=%d k=%d del=%.4f val=%.4g v2=%.4g osc=%.2e tr:",r,n,M,(int)best.size(),del,sb,s2,osc); for(D x:tr)printf(" %.5f",x); if(mode!="const") printf(" al=%.3g A=%.4g",al,A); puts("");}
 }
 printf("mode %s seed %ld runs %d converged %ld by stage:",mode.c_str(),seed,runs,conv); for(long x:st)printf(" %ld",x); printf(" unconverged %ld (lossless cycles in %ld)\n",un,cyc);
}
