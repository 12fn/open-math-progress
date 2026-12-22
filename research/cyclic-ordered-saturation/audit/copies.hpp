// Copy finder written by the referee. Linear pattern given as partner array; cyclic = all rotations of the pattern.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> VI; typedef unsigned long long U;
struct Host{int n; vector<vector<char>> a; Host(int n):n(n),a(n,vector<char>(n,0)){} void add(int u,int v){a[u][v]=a[v][u]=1;} int m()const{int s=0;for(auto&r:a)for(char c:r)s+=c;return s/2;}};
VI word(const VI&m){ // links 1..k; decorations m
  int k=m.size(); VI open(k+1),par; auto push=[&](){par.push_back(-1);return (int)par.size()-1;};
  for(int i=1;i<=k;i++){open[i]=push(); if(i>1){int c=push();par[c]=open[i-1];par[open[i-1]]=c;}
    for(int j=0;j<m[i-1];j++){int x=push(),y=push();par[x]=y;par[y]=x;}}
  int c=push();par[c]=open[k];par[open[k]]=c; return par;}
VI rot(const VI&p,int r){int n=p.size();VI q(n);for(int i=0;i<n;i++)q[i]=(p[(i+r)%n]-r+n)%n;return q;}
VI refl(const VI&p){int n=p.size();VI q(n);for(int i=0;i<n;i++)q[n-1-i]=n-1-p[i];return q;}
struct Finder{const Host&h;const VI&p;VI f;int P; Finder(const Host&h,const VI&p):h(h),p(p),f(p.size(),-1),P(p.size()){}
  vector<int> blocked;
  bool go(int i,int last){ if(i==P)return true;
    // next forced (already assigned) position
    if(f[i]>=0){return f[i]>last&&go(i+1,f[i]);}
    int nx=i;while(nx<P&&f[nx]<0)nx++;
    int hi=(nx<P?f[nx]:h.n)-(nx-i); // max vertex for i
    int q=p[i]; // opener
    for(int v=last+1;v<=hi;v++){
      // partner bounds
      int lo=v+(q-i); int nq=q+1; while(nq<P&&f[nq]<0)nq++; int up=(nq<P?f[nq]:h.n)-(nq-q);
      int pq=q-1; while(pq>i&&f[pq]<0)pq--; if(pq>i)lo=max(lo,f[pq]+(q-pq));
      for(int w=lo;w<=up;w++)if(h.a[v][w]){f[i]=v;f[q]=w; if(go(i+1,v))return true; f[i]=f[q]=-1;}
    } return false;}
};
bool haslin(const Host&h,const VI&p,VI*out=0){ if(h.n<(int)p.size())return false; Finder F(h,p); bool r=F.go(0,-1); if(r&&out)*out=F.f; return r;}
bool hascyc(const Host&h,const VI&p){ set<VI> S; for(int r=0;r<(int)p.size();r++)S.insert(rot(p,r)); for(auto&q:S)if(haslin(h,q))return true; return false;}
bool has(const Host&h,const VI&p,bool cyc){return cyc?hascyc(h,p):haslin(h,p);}
// returns "" if saturated
string sat(const Host&h0,const VI&p,bool cyc,function<bool(int,int)> which=[](int,int){return true;}){ Host h=h0; if(has(h,p,cyc))return "CONTAINS COPY";
  for(int u=0;u<h.n;u++)for(int v=u+1;v<h.n;v++)if(!h.a[u][v]&&which(u,v)){h.add(u,v);bool ok=has(h,p,cyc);h.a[u][v]=h.a[v][u]=0;if(!ok)return "no copy from "+to_string(u)+","+to_string(v);} return "";}
