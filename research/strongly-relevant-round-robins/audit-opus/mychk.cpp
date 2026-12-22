// independent checker, written from the prose format in proof.md only.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint8_t u8;
[[noreturn]] void bad(const char*m,long r){printf("FAIL %s at %ld\n",m,r);exit(1);}
int main(int c,char**v){int n=atoi(v[1]);bool mut=c>3;ifstream f(v[2],ios::binary);vector<u8>b((istreambuf_iterator<char>(f)),{});
 auto w=[&](size_t o){return (u32)b[o]|(u32)b[o+1]<<8|(u32)b[o+2]<<16|(u32)b[o+3]<<24;};
 if(b.size()<8||w(0)!=(u32)n)bad("n",-1);size_t N=w(4),L=2+2*(4+n);if(b.size()!=8+N*L)bad("size",-1);
 struct St{array<u8,12>s;array<uint16_t,12>g;bool ok=false;};vector<St>st(N);
 // root = complete graph, zero scores
 for(int i=0;i<n;i++){st[0].s[i]=0;st[0].g[i]=((1<<n)-1)&~(1<<i);}st[0].ok=true;
 long leaves=0,dis=0,merged=0;
 vector<u32>indeg(N);
 vector<double>paths(N,0);paths[0]=1;double tot=0; // number of labelled histories
 for(size_t r=0;r<N;r++){St&x=st[r];if(!x.ok)bad("unreached",r);size_t o=8+r*L;int p=b[o],q=b[o+1];
  if(p>=n||q>=n||p==q)bad("pair",r);if(!(x.g[p]>>q&1)||!(x.g[q]>>p&1))bad("absent",r);
  auto R=[&](int i){return __builtin_popcount(x.g[i]);};
  // paper's theta/lambda, Theorem 5
  for(int t:{p,q}){int th=-1,la=-1;bool any=false;int o2=t==p?q:p;
    int mn=99,mx=-1;for(int j=0;j<n;j++)if(j!=t){if(mut&&j!=o2)continue; if(x.s[j]>=x.s[t])mn=min<int>(mn,x.s[j]);if(x.s[j]<=x.s[t])mx=max<int>(mx,x.s[j]+R(j));}
    if(mn<99)th=R(t)+x.s[t]-mn;if(mx>=0)la=mx-x.s[t];any=max(th,la)>=0;if(!any)bad("irrelevant",r);}
  if(max<int>(x.s[p],x.s[q])>min<int>(x.s[p]+R(p),x.s[q]+R(q)))dis++;
  for(int k=0;k<2;k++){size_t z=o+2+k*(4+n);u32 t=w(z);int win=k?q:p;St y;y.s.fill(0);y.g.fill(0);
   array<uint16_t,12>g=x.g;auto s=x.s;g[p]&=~(1<<q);g[q]&=~(1<<p);s[win]++;
   u32 seen=0;for(int i=0;i<n;i++){int a=b[z+4+i];if(a>=n||(seen>>a&1))bad("perm",r);seen|=1u<<a;}
   for(int i=0;i<n;i++){int a=b[z+4+i];y.s[a]=s[i];for(int j=0;j<n;j++)if(g[i]>>j&1)y.g[a]|=1<<b[z+4+j];}
   bool done=true;for(int i=0;i<n;i++)if(y.g[i])done=false;
   if(t==0xffffffffu){if(!done)bad("early leaf",r);leaves++;continue;}
   if(done)bad("missed leaf",r);if(t>=N)bad("destination",r);
   if(st[t].ok){merged++;if(memcmp(&st[t].s,&y.s,12)||memcmp(&st[t].g,&y.g,24))bad("merge mismatch",r);}else{st[t]=y;st[t].ok=true;}
  }}
{vector<vector<u32>>lay(n*(n-1)/2+1);for(size_t r=0;r<N;r++){int e=0;for(int i=0;i<n;i++)e+=__builtin_popcount(st[r].g[i]);lay[e/2].push_back(r);}for(int e=n*(n-1)/2;e>0;e--)for(u32 r:lay[e])for(int k=0;k<2;k++){u32 t=w(8+r*L+2+k*(4+n));if(t==0xffffffffu)tot+=paths[r];else paths[t]+=paths[r];}}
 printf("OK n=%d internal=%zu leafarcs=%ld disjoint=%ld merges=%ld  log2(histories)=%.6f expect %d\n",n,N,leaves,dis,merged,log2(tot),n*(n-1)/2);
}
