// Exhaustive over all schedules of m calls of k people (call graphs, all n at once, uncalled people allowed).
// Tests the gap claim of proof.md sections 4, 5: for m = 2g-3 and m = 2g-2 (m >= g) the deficit is 0 or at least the greedy deficit.
// Prints for each such n the smallest nonzero deficit and whether deficit 0 occurs. Usage: exhaust_gap k m
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error refusing to build without assertions
#endif
#include <cassert>
typedef long long L; int k,m,w[12][12],in_[12],out_[12]; std::vector<L> pos; std::vector<char> zero; L cnt=0;
void leaf(){int E=0;for(int t=0;t<m;t++)E+=in_[t];int c=k*m-E;if(c<k)return;cnt++;int r[12];L D=0;int full=(1<<m)-1;
 for(int t=0;t<m;t++){r[t]=1<<t;for(int s=0;s<t;s++)if(w[s][t])r[t]|=r[s];int miss=full&~r[t];L F=0;for(int s=0;s<m;s++)if(miss>>s&1)F+=k-in_[s];D+=F*(k-out_[t]);}
 if(D==0)zero[c]=1;else if(pos[c]<0||D<pos[c])pos[c]=D;}
void rec(int s,int t){if(s==m-1){leaf();return;}if(t==m){rec(s+1,s+2);return;}
 int hi=k-out_[s];if(k-in_[t]<hi)hi=k-in_[t];
 for(int x=0;x<=hi;x++){w[s][t]=x;in_[t]+=x;out_[s]+=x;rec(s,t+1);in_[t]-=x;out_[s]-=x;}w[s][t]=0;}
int main(int a,char**v){k=atoi(v[1]);m=atoi(v[2]);int top=k*m;pos.assign(top+1,-1);zero.assign(top+1,0);rec(0,1);
 printf("k=%d m=%d graphs=%lld:",k,m,cnt);int q=k-1;
 for(int n=k;n<=top;n++){int g=(n-1+q-1)/q,J=2*g-2-m,r=n-1-(g-1)*q;if(m<g||(J!=0&&J!=1))continue;
  L best=-1;for(int c=k;c<=n;c++){L u=n-c,extra=u*(n-1)+c*u; // uncalled people miss and are missed
   if(zero[c]&&extra>0&&(best<0||extra<best))best=extra;if(pos[c]>=0&&(best<0||pos[c]+extra<best))best=pos[c]+extra;}
  L Dg=J?(L)r*r+2*r*q:(L)r*r;printf(" n%d(J%d,r%d):%s%lld>=%lld",n,J,r,zero[n]?"0,":"",best,Dg);fflush(stdout);assert(best>=Dg);}
 printf(" ok\n");}
