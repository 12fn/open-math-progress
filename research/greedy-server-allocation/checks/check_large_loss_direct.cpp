// Program 2 for the 101-centre example: weights straight from the definition, plain convolutions, long double.
// Only sums and products of positive numbers occur, so each computed value has relative error below
// (number of roundings on a path) * 2^-64 < 1e5 * 6e-20 < 1e-14.  Every comparison is required to hold by 1e-10.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cmath>
typedef long double D; typedef std::vector<D> V; const int K=100,N=580;
#define NEED(x) do{ if(!(x)){ printf("FAILED line %d\n",__LINE__); exit(1);} }while(0)
V w(D load,int c){ V v(N+1); v[0]=1; for(int n=1;n<=N;n++) v[n]=v[n-1]*load/std::min(n,c); return v; }
V conv(const V&a,const V&b){ V r(N+1,0); for(int s=0;s<=N;s++) for(int i=0;i<=s;i++) r[s]+=a[i]*b[s-i]; return r; }
std::vector<V> pw[7];
const D scale=0.33L;                            // weights carry scale^n to stay in range
D TH(const V&a,const V&b){ D x=0,y=0; for(int i=0;i<=N;i++) y+=a[i]*b[N-i]; for(int i=0;i<N;i++) x+=a[i]*b[N-1-i]; return scale*x/y; }
int main(int argc,char**){ if(argc>1){ printf("unknown argument\n"); return 1; } D H=3.14L; V one(N+1,0); one[0]=1;
 for(int c=1;c<=5;c++){ V f=w(H*scale,c); pw[c].push_back(one); for(int k=1;k<=K;k++) pw[c].push_back(conv(pw[c].back(),f)); }
 long compared=0; int l=1; int cnt[7]={0,K,0,0,0,0,0}; D m=1;
 auto th=[&](int li,int*n){ V a=w(scale,li),b=one; int big=0; for(int c=1;c<=5;c++) if(n[c]>n[big]) big=c;
   for(int c=1;c<=5;c++) if(c!=big&&n[c]) a=conv(a,pw[c][n[c]]);
   return TH(a,pw[big][n[big]]); };
 for(int total=K+1; total<401; total++){ D val[7]; val[0]=th(l+1,cnt); int b=0; NEED(std::isfinite(val[0])&&val[0]>0);
   for(int c=1;c<=4;c++){ val[c]=-1; if(cnt[c]){ cnt[c]--;cnt[c+1]++; val[c]=th(l,cnt); cnt[c]++;cnt[c+1]--; NEED(std::isfinite(val[c])&&val[c]>0); } }
   for(int c=1;c<=4;c++) if(val[c]>val[b]) b=c;
   for(int c=0;c<=4;c++) if(c!=b&&val[c]>0){ D g=1-val[c]/val[b]; NEED(g>1e-10L); m=std::min(m,g); compared++; }
   if(b==0) l++; else { cnt[b]--; cnt[b+1]++; } }
 NEED(l==2&&cnt[3]==1&&cnt[4]==99); int best[7]={0,0,0,0,K,0,0}; D g=th(2,cnt),o=th(1,best);
 NEED(fabsl(1-g/o-0.0409363845659L)<1e-10L); NEED(m>1.16e-5L&&m<1.17e-5L); NEED(compared==596); printf("greedy (2; 4^99, 3) TH %.9Lf, (1; 4^100) TH %.9Lf, loss %.6Lf, smallest relative margin %.3Le\n",g,o,1-g/o,m);
 printf("CHECK PASSED\n"); }
