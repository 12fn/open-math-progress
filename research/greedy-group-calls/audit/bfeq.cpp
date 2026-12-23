// Written by the first AI referee for the additions at the end of the report. Changed for this page only by this header and the marked exits.
// as bf.cpp; also tests Proposition 12 (equality.md) at m = 2g-2
// Independent brute force from the definition. State = multiset of n knowledge sets, modulo renaming of items.
// usage: bf n k mmax maxstates
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 H;
int n,k; typedef array<u32,18> St;
static u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
void canon(St&s){ // colour refinement on rows/cols with individualisation of columns; ties broken arbitrarily (only costs duplicates)
  u64 r[18],c[18]; for(int i=0;i<n;i++)r[i]=1,c[i]=2;
  auto refine=[&]{ int last=0; for(int it=0;it<2*n;it++){ u64 nr[18],nc[18];
      for(int i=0;i<n;i++){u64 a=0; for(int j=0;j<n;j++) if(s[i]>>j&1)a+=mix(c[j]+77); nr[i]=mix(r[i]*3+a);} memcpy(r,nr,sizeof r);
      for(int j=0;j<n;j++){u64 a=0; for(int i=0;i<n;i++) if(s[i]>>j&1)a+=mix(r[i]+99); nc[j]=mix(c[j]*5+a);} memcpy(c,nc,sizeof c);
      set<u64> q(c,c+n); set<u64> p(r,r+n); int z=q.size()+p.size(); if(z==last)break; last=z; } };
  refine();
  u32 col[18]; for(int j=0;j<n;j++){col[j]=0; for(int i=0;i<n;i++) if(s[i]>>j&1) col[j]|=1u<<i;}
  while(1){ int best=-1; for(int a=0;a<n;a++) for(int b=0;b<n;b++) if(a!=b&&c[a]==c[b]&&col[a]!=col[b]&&(best<0||c[a]<c[best]))best=a;
    if(best<0)break; c[best]=mix(c[best]^0x1234567); refine(); }
  vector<int> o(n); iota(o.begin(),o.end(),0); stable_sort(o.begin(),o.end(),[&](int a,int b){return c[a]<c[b];});
  St t; t.fill(0); for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(s[i]>>o[j]&1) t[i]|=1u<<j;
  sort(t.begin(),t.begin()+n); s=t; }
struct HH{size_t operator()(const H&h)const{return (size_t)h;}};
H hsh(const St&s){u64 a=1,b=2; for(int i=0;i<n;i++){a=mix(a*31+s[i]+7);b=mix(b*37+s[i]+1234567);} return (H)a<<64|b;}
int tot(const St&s){int t=0;for(int i=0;i<n;i++)t+=__builtin_popcount(s[i]);return t;}
template<class F> void calls(const St&s,F f){ // s sorted: rows equal are adjacent
  vector<pair<int,int>> cl; for(int i=0;i<n;){int j=i;while(j<n&&s[j]==s[i])j++;cl.push_back({i,j-i});i=j;}
  int x[18]; function<void(int,int,u32)> rec=[&](int c,int left,u32 U){
    if(left==0){ St t=s; for(int d=0;d<c;d++)for(int e=0;e<x[d];e++)t[cl[d].first+e]=U; f(t); return;}
    if(c==(int)cl.size())return;
    for(int y=0;y<=min(left,cl[c].second);y++){x[c]=y;rec(c+1,left-y,y?U|s[cl[c].first]:U);} };
  rec(0,k,0);}
long eqn=0,eqbad=0;
int main(int ac,char**av){ n=atoi(av[1]);k=atoi(av[2]);int mm=atoi(av[3]);size_t cap=atoll(av[4]);
  int q=k-1,g=(n-1+q-1)/q,r=n-1-(g-1)*q;
  auto G=[&](int m){ long T=0; if(m<g){T=n;for(int t=1;t<=m;t++)T+=q*(1+t*q);return T;} int M=n-1-(m-g+1)*q; T=n*n; for(int i=1;i<=M;i++)T-=r+q*((i-1)/q); return T;};
  St s0; s0.fill(0); for(int i=0;i<n;i++)s0[i]=1u<<i; canon(s0);
  vector<St> fr{s0},gr{s0}; bool full=true; int comp=-1;
  for(int m=1;m<=mm;m++){
    // greedy
    set<int> gt; {unordered_set<H,HH> seen; vector<St> ng; for(auto&s:gr){int b=0; calls(s,[&](St&t){b=max(b,tot(t));}); calls(s,[&](St&t){if(tot(t)==b){St u=t;canon(u);if(seen.insert(hsh(u)).second)ng.push_back(u);}});} for(auto&s:ng)gt.insert(tot(s)); gr.swap(ng);}
    int mx=0,dc=1e9,du=1e9; bool store=m<mm; unordered_set<H,HH> seen; vector<St> nf;
    for(auto&s:fr) calls(s,[&](St&t){int T=tot(t); mx=max(mx,T); if(m==2*g-2 && n*n-T==r*r){eqn++; u32 miss=0; int bad=0,rows=0; for(int i=0;i<n;i++){u32 z=((1u<<n)-1)&~t[i]; if(z){rows++; if(miss&&miss!=z)bad=1; miss=z;}} if(bad||rows!=r||__builtin_popcount(miss)!=r)eqbad++;} int D=n*n-T; if(D>0){bool unc=false; for(int i=0;i<n;i++) if((t[i]&(t[i]-1))==0)unc=true; if(unc)du=min(du,D);else dc=min(dc,D);}
       if(store){St u=t;canon(u);if(seen.insert(hsh(u)).second){nf.push_back(u); if(nf.size()>cap){printf("CAP n=%d k=%d m=%d\n",n,k,m);exit(0);}}}});
    if(mx==n*n&&comp<0)comp=m;
    string st="ok"; if(gt.size()!=1||*gt.begin()!=G(m))st="GREEDY-FORMULA-BAD"; if(comp<0&&mx!=G(m))st="MAIN-FALSE";
    int J=2*g-2-m; if(m>=g&&(J==0||J==1)){int Dg=n*n-G(m); if(dc<Dg||du<Dg)st+=" GAP-FALSE"; if((J==0)&&((mx==n*n)!=(g>=r+2)))st+=" COMPL-RULE-BAD"; if(J==1&&mx==n*n)st+=" 2g-3-COMPLETES";}
    printf("n=%d k=%d g=%d r=%d m=%d J=%d max=%d greedy=%s G=%ld minD+called=%d minD+uncalled=%d states=%zu %s\n",n,k,g,r,m,J,mx,[&]{string z;for(int x:gt)z+=to_string(x)+",";return z;}().c_str(),G(m),dc==(int)1e9?-1:dc,du==(int)1e9?-1:du,nf.size(),st.c_str()); fflush(stdout); if(st!="ok")exit(1); /* exit added for this page */
    if(m==2*g-2){printf("EQ schedules %ld bad %ld\n",eqn,eqbad); if(eqbad)exit(1); /* exit added for this page */} fr.swap(nf); if(comp>=0&&m>=2*g-1)break; }
}
