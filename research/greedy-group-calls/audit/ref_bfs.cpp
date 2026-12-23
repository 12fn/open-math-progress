// Written by the second AI referee, in a separate session on another machine, before that session opened our programs. Published unchanged apart from this header.
// Usage: ref_bfs n k STATELIMIT
// Referee's own exact search, straight from the definition.
// State: n knowledge sets (bitmasks). A call = any k people; all get the union.
// BFS level by level over ALL states up to renaming. The renaming used is a heuristic normal form:
// it is always a true simultaneous permutation of people and items, so states are never merged wrongly.
// Output per m: largest total, least positive deficit (all / all people called), greedy totals (every tie followed), formula.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned short u16;
const int MX=12; int n,k; typedef array<u16,MX> S;
struct H{size_t operator()(const S&s)const{u64 h=1469598103934665603ULL;for(int i=0;i<n;i++){h^=s[i];h*=1099511628211ULL;h^=h>>29;}return h;}};
static inline u64 mix(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;return x^(x>>32);}
S norm(const S&s){u64 c[MX],d[MX];for(int i=0;i<n;i++)c[i]=1;
 for(int it=0;it<4;it++){for(int i=0;i<n;i++){u64 a=0,b=0;for(int j=0;j<n;j++){if(s[i]>>j&1)a+=mix(c[j]+17);if(s[j]>>i&1)b+=mix(c[j]+91);}d[i]=mix(c[i]*3+mix(a)*5+mix(b)*7);}memcpy(c,d,sizeof c);}
 int p[MX];for(int i=0;i<n;i++)p[i]=i;
 // individualise-and-refine once per tie, first member taken (heuristic)
 for(int round=0;round<n;round++){sort(p,p+n,[&](int a,int b){return c[a]<c[b];});int t=-1;for(int i=0;i+1<n;i++)if(c[p[i]]==c[p[i+1]]){t=p[i];break;}if(t<0)break;
  c[t]=mix(c[t]+12345);for(int it=0;it<2;it++){for(int i=0;i<n;i++){u64 a=0,b=0;for(int j=0;j<n;j++){if(s[i]>>j&1)a+=mix(c[j]+17);if(s[j]>>i&1)b+=mix(c[j]+91);}d[i]=mix(c[i]*3+mix(a)*5+mix(b)*7);}memcpy(c,d,sizeof c);}}
 sort(p,p+n,[&](int a,int b){return c[a]<c[b];});int inv[MX];for(int i=0;i<n;i++)inv[p[i]]=i;S r;r.fill(0);
 for(int i=0;i<n;i++){u16 x=0;for(int j=0;j<n;j++)if(s[p[i]]>>j&1)x|=1<<inv[j];r[i]=x;}return r;}
int tot(const S&s){int t=0;for(int i=0;i<n;i++)t+=__builtin_popcount(s[i]);return t;}
int formula(int m){int q=k-1,g=(n-1+q-1)/q;if(m<g){int t=n;for(int i=1;i<=m;i++)t+=q*(1+i*q);return t;}
 int M=n-1-(m-g+1)*q,r=n-1-(g-1)*q,t=n*n;for(int i=1;i<=M;i++)t-=r+q*((i-1)/q);return t;}
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);size_t lim=atoll(v[3]);int q=k-1,g=(n-1+q-1)/q;vector<int> calls;for(int m=0;m<1<<n;m++)if(__builtin_popcount(m)==k)calls.push_back(m);
 S s;s.fill(0);for(int i=0;i<n;i++)s[i]=1<<i;vector<S> cur{s};unordered_set<S,H> gr{s};int r=n-1-(g-1)*q;
 printf("n=%d k=%d g=%d r=%d\n",n,k,g,r);
 for(int m=1;m<=2*g-1;m++){bool last=(m==2*g-1);
  unordered_set<S,H> g2;set<int> gt;for(auto&x:gr){int best=-1;for(int pass=0;pass<2;pass++)for(int cl:calls){u16 u=0;int o=0;for(int i=0;i<n;i++)if(cl>>i&1)u|=x[i],o+=__builtin_popcount(x[i]);int ga=k*__builtin_popcount(u)-o;if(!pass)best=max(best,ga);else if(ga==best){S y=x;for(int i=0;i<n;i++)if(cl>>i&1)y[i]=u;gt.insert(tot(y));g2.insert(norm(y));}}}gr.swap(g2);
  // last two levels: do not store, only score, if storage would be too big
  unordered_set<S,H> nx;int best=0,mp=1<<30,mpc=1<<30;bool store=!last;bool over=false;
  for(auto&x:cur){int tx=tot(x);for(int cl:calls){u16 u=0;int o=0;for(int i=0;i<n;i++)if(cl>>i&1)u|=x[i],o+=__builtin_popcount(x[i]);int ga=k*__builtin_popcount(u)-o;int T=tx+ga;best=max(best,T);int D=n*n-T;
    if(D>0){mp=min(mp,D);if(D<mpc){bool ok=true;for(int i=0;i<n;i++)if(!(cl>>i&1)&&__builtin_popcount(x[i])<2)ok=false;if(ok)mpc=D;}}
    if(store&&ga>0&&!over){S y=x;for(int i=0;i<n;i++)if(cl>>i&1)y[i]=u;nx.insert(norm(y));if(nx.size()>lim)over=true;}}}
  int f=formula(m);bool completes=best==n*n;bool gok=gt.size()==1&&*gt.begin()==f;
  printf(" m=%d J=%d best=%d formula=%d greedy={",m,2*g-2-m,best,f);for(int t:gt)printf("%d ",t);printf("} Dg=%d minposD=%d minposD_allcalled=%d states=%zu %s%s%s\n",n*n-f,mp==1<<30?-1:mp,mpc==1<<30?-1:mpc,cur.size(),gok?"greedy-ok ":"GREEDY-BAD ",completes?"completes ":"",(!completes&&best!=f)?"OPT-BAD":(completes?"":"opt-ok"));fflush(stdout);
  if(over){puts(" state limit reached, stop");break;}cur.assign(nx.begin(),nx.end());}
}
