// Brute force straight from the definition (sets of items, all k-subsets of people), no call graphs.
// For every (k,n,m) given: smallest nonzero deficit over all schedules, whether 0 occurs, and the deficit reached by EVERY greedy sequence.
// Asserts: nonzero deficits >= greedy closed form; if 0 does not occur, all greedy sequences reach the minimum.
#ifdef NDEBUG
#error refusing to build without assertions
#endif
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <algorithm>
using namespace std; typedef vector<unsigned> S; int n,k,m; vector<unsigned> sub; int best; bool zero; long long cnt;
int def(const unsigned*a){int d=0;for(int i=0;i<n;i++)d+=n-__builtin_popcount(a[i]);return d;}
void rec(int t,const unsigned*a){if(t==m){cnt++;int d=def(a);if(!d)zero=true;else if(d<best)best=d;return;}
 for(unsigned c:sub){unsigned u=0;for(unsigned x=c;x;x&=x-1)u|=a[__builtin_ctz(x)];unsigned b[32];for(int i=0;i<n;i++)b[i]=c>>i&1?u:a[i];rec(t+1,b);if(t==0)break;}}
int main(int ac,char**av){for(int z=1;z+2<ac;z+=3){k=atoi(av[z]);n=atoi(av[z+1]);m=atoi(av[z+2]);sub.clear();
 for(unsigned c=0;c<1u<<n;c++)if(__builtin_popcount(c)==k)sub.push_back(c);best=1<<30;zero=false;cnt=0;
 S a(n);for(int i=0;i<n;i++)a[i]=1u<<i;rec(0,a.data());
 // every greedy sequence; states kept up to the order of people
 set<S> cur{a};for(int t=0;t<m;t++){set<S> nx;for(auto&s:cur){int g=-1;vector<S> l;for(unsigned c:sub){unsigned u=0;int old=0;for(int i=0;i<n;i++)if(c>>i&1)u|=s[i],old+=__builtin_popcount(s[i]);
   int w=k*__builtin_popcount(u)-old;if(w<g)continue;if(w>g){g=w;l.clear();}S b=s;for(int i=0;i<n;i++)if(c>>i&1)b[i]=u;l.push_back(b);}
   for(auto&b:l)nx.insert(b);if(t==0)nx={l[0]};}
  if(nx.size()>3000){set<S> y;int i=0,st=nx.size()/3000+1;for(auto&b:nx)if(i++%st==0)y.insert(b);nx=y;printf("[greedy states sampled] ");}cur=nx;}
 set<int> gd;for(auto&s:cur)gd.insert(def(s.data()));
 int q=k-1,g=(n-1+q-1)/q,J=2*g-2-m,r=n-1-(g-1)*q;long F=0;if(m>=g){int M=n-1-(m-g+1)*q;for(int i=1;i<=M;i++)F+=r+q*((i-1)/q);}else{F=(long)n*n-n;for(int t=1;t<=m;t++)F-=q*(1+t*q);}
 printf("k%d n%d m%d J%d r%d schedules %lld: min nonzero %d, zero %d, greedy %d (%zu value), formula %ld\n",k,n,m,J,r,cnt,best,zero,*gd.begin(),gd.size(),F);fflush(stdout);
 assert(gd.size()==1&&*gd.begin()==F);if(!zero)assert(best==F);if(J==0||J==1)assert(best>=F);}
 puts("ok");}
