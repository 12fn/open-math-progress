// The statement of equality.md, over all schedules of m = 2g-2 >= g calls of k people (call graphs, all n at once).
// Whenever the number of missing pairs is r^2: exactly r people miss something and all of them miss the same r items.
// One uncalled person already gives more than r^2, so only schedules that call everybody are listed. Usage: exhaust_equality k m
#ifdef NDEBUG
#error refusing to build without assertions
#endif
#include <cassert>
#include <cstdio>
#include <cstdlib>
typedef long long L; int k,m,w[12][12],in_[12],out_[12]; L cnt=0,eq=0;
#define WANT r
void leaf(){int E=0;for(int t=0;t<m;t++)E+=in_[t];int n=k*m-E,q=k-1;if(n<k)return;int g=(n-1+q-1)/q,r=n-1-(g-1)*q;if(m!=2*g-2||m<g)return;cnt++;
 int a[12],full=(1<<m)-1;L D=0;int enders=0,items=0;for(int t=0;t<m;t++){a[t]=1<<t;for(int s=0;s<t;s++)if(w[s][t])a[t]|=a[s];int F=0;for(int s=0;s<m;s++)if((full&~a[t])>>s&1)F+=k-in_[s];
  int l=k-out_[t];D+=(L)F*l;if(F&&l)enders+=l;}
 // items missed by somebody = starters at calls missed by a call that has an ender
 int un=0;for(int t=0;t<m;t++)if(out_[t]<k)un|=full&~a[t];for(int s=0;s<m;s++)if(un>>s&1)items+=k-in_[s];
 assert(D==0||D>=(L)r*r);
 if(D==(L)r*r){eq++;assert(enders==WANT);assert(items==r);}}
void rec(int s,int t){if(s==m-1){leaf();return;}if(t==m){rec(s+1,s+2);return;}
 int hi=k-out_[s];if(k-in_[t]<hi)hi=k-in_[t];
 for(int x=0;x<=hi;x++){w[s][t]=x;in_[t]+=x;out_[s]+=x;rec(s,t+1);in_[t]-=x;out_[s]-=x;}w[s][t]=0;}
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);rec(0,1);assert(eq>0);printf("k=%d m=%d schedules %lld, with r^2 missing pairs %lld: ok\n",k,m,cnt,eq);}
