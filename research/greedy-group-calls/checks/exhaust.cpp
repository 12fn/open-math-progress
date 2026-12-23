// Exhaustive: every directed multigraph on m ordered calls with in/out degree <= k (so every schedule of m calls,
// for every n at once, uncalled people allowed). For each n with no complete schedule the largest total must equal the greedy total.
// Usage: exhaust k m
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error refusing to build without assertions
#endif
#include <cassert>
typedef long long L; int k,m,w[12][12],in_[12],out_[12]; std::vector<L> best; L cnt=0;
void leaf(){int E=0;for(int t=0;t<m;t++)E+=in_[t];int c=k*m-E; /*called people*/ if(c<k)return;cnt++;
 int r[12];L N=0;for(int t=0;t<m;t++){r[t]=1<<t;for(int s=0;s<t;s++)if(w[s][t])r[t]|=r[s];L F=0;for(int s=0;s<=t;s++)if(r[t]>>s&1)F+=k-in_[s];N+=F*(k-out_[t]);}
 if(N>best[c])best[c]=N;}
void rec(int s,int t){if(s==m-1){leaf();return;}if(t==m){rec(s+1,s+2);return;}
 int hi=k-out_[s];if(k-in_[t]<hi)hi=k-in_[t];
 for(int x=0;x<=hi;x++){w[s][t]=x;in_[t]+=x;out_[s]+=x;rec(s,t+1);in_[t]-=x;out_[s]-=x;}w[s][t]=0;}
L G(int n){L q=k-1,g=(n-1+q-1)/q;if(m<g){L N=n-1-m*q+k*(1+m*q);for(int t=1;t<m;t++)N+=q*(1+t*q);return N;}
 L left=n-1-(m-g+1)*q,d=n-1-(g-1)*q,D=0;while(left>0){L c=left<q?left:q;D+=c*d;left-=c;d+=q;}return (L)n*n-D;}
int main(int a,char**v){k=atoi(v[1]);m=atoi(v[2]);int top=k*m;best.assign(top+1,-1);rec(0,1);
 // allow uncalled people: total(n) = max over called c<=n of best[c]+(n-c)
 printf("k=%d m=%d graphs=%lld:",k,m,cnt);
 for(int n=k;n<=top;n++){L b=-1;for(int c=k;c<=n;c++)if(best[c]>=0&&best[c]+n-c>b)b=best[c]+n-c;
  L g=G(n);if(b==(L)n*n){if(g<b)printf(" n%d:complete(greedy short %lld)",n,b-g);continue;}
  if(b!=g){printf(" n%d:MAX %lld GREEDY %lld",n,b,g);fflush(stdout);assert(b==g);} }
 printf(" ok, all incomplete n equal greedy\n");}
