// all jump values s/sqrt t, exact comparisons; fixed n, tied or +1; direct DP without replacement (long double), no dropping
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <numeric>
using namespace std; typedef long long L; typedef __int128 I; typedef long double D;
// P(exists t: S_t >= sqrt(P/Q) sqrt t) , strict -> >
static D risk(L P,L Q,int n,int A,bool strict,vector<D>&c,vector<D>&d){int DD=n-A; int W=n+2; c.assign(2*n+6,0);d.assign(2*n+6,0);c[W]=1;D hit=0;
  // reversed roles: backward not used; forward law with step probs (A-a)/(n-t)
  for(int t=1;t<=n;t++){ int lo=-t,hi=t; for(int s=lo;s<=hi;s+=2){D x=0; int a1=(t-1+s-1)/2; if(s-1>=-(t-1)&&s-1<=t-1){D v=c[W+s-1]; if(v>0) x+=v*(A-a1)/(D)(n-t+1);} 
      if(s+1<=t-1&&s+1>=-(t-1)){int a2=(t-1+s+1)/2,d2=t-1-a2; D v=c[W+s+1]; if(v>0) x+=v*(DD-d2)/(D)(n-t+1);} 
      if(s>0&&x>0){I l=(I)s*s*Q,r=(I)P*t; if(strict?l>r:l>=r){hit+=x;x=0;}} d[W+s]=x;} swap(c,d);} return hit;}
int main(int c,char**v){double bmin=atof(v[1]);vector<D> x,y; for(int i=2;i<c;i++){int n=atoi(v[i]),A=(n+1)/2;
  map<double,pair<L,L>> J; for(int t=1;t<=n;t++)for(int s=t%2?1:2;s<=t;s+=2){int a=(t+s)/2;if(a>A||t-a>n-A)continue;L P=(L)s*s,Q=t,g=gcd(P,Q);double b=s/sqrt((double)t);if(b>=bmin)J[b]={P/g,Q/g};}
  D best=0;double bb=0;L bp=0,bq=0;int nf=0;double prevb=0; double amax=0,amin=1; 
  for(auto&e:J){D r=risk(e.second.first,e.second.second,n,A,false,x,y);D z=(e.first-1-0.075L*logl(n))/0.7L; if(z<0)continue; D a=.5L*erfcl(z/sqrtl(2.0L)); D q=r/a; if(q>best){best=q;bb=e.first;bp=e.second.first;bq=e.second.second;} if(q>1){nf++;if(a>amax)amax=a;if(a<amin)amin=a;}}
  printf("n=%d jumps=%zu failures=%d best ratio=%.8Lf at b^2=%lld/%lld b=%.6f alphas %.4g..%.4g\n",n,J.size(),nf,best,bp,bq,bb,amin,amax);fflush(stdout);} }
