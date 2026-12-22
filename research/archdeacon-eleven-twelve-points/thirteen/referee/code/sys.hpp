// Referee's own primitives. Written before reading search.cpp.
#pragma once
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128;
struct Sys{ int n=0; uint8_t r[13][12]; };           // r[v] = cycle at v
typedef array<u64,13> Key;                            // packed canonical rows (unused = 0)
static int hexv(char c){ return c<='9'?c-'0':(c>='a'?c-'a'+10:c-'A'+10);}
static bool parse(const string&s,Sys&x){ stringstream ss(s); string t; int i=0; while(ss>>t){ for(size_t j=0;j<t.size();j++)x.r[i][j]=hexv(t[j]); i++; } x.n=i; return i>0; }
static string str(const Sys&x){ string s; for(int i=0;i<x.n;i++){ if(i)s+=' '; for(int j=0;j<x.n-1;j++)s+="0123456789ABC"[x.r[i][j]]; } return s; }
// literal: restricted cycle at v of the triple a,b,c in list order?
static inline bool fwd(const uint8_t p[13][13],int v,int a,int b,int c){ int x=p[v][a],y=p[v][b],z=p[v][c]; return (x<y&&y<z)||(y<z&&z<x)||(z<x&&x<y); }
static void posn(const Sys&x,uint8_t p[13][13]){ for(int i=0;i<x.n;i++)for(int j=0;j<x.n-1;j++)p[i][x.r[i][j]]=j; }
static inline bool badq(const uint8_t p[13][13],int a,int b,int c,int d){ bool A=fwd(p,a,b,c,d),B=fwd(p,b,a,c,d),C=fwd(p,c,a,b,d),D=fwd(p,d,a,b,c); return !(A!=B&&B!=C&&C!=D); }
// score, deletion scores, and whether an even five-set exists
static int score(const Sys&x,int*del=nullptr,bool*even5=nullptr){ uint8_t p[13][13]; posn(x,p); int n=x.n,s=0; int inc[13]={0}; static thread_local bool B[13][13][13][13];
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){ bool z=badq(p,a,b,c,d); B[a][b][c][d]=z; if(z){s++;inc[a]++;inc[b]++;inc[c]++;inc[d]++;} }
 if(del)for(int i=0;i<n;i++)del[i]=s-inc[i];
 if(even5){ *even5=false; for(int a=0;a<n&&!*even5;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++) if(!((B[a][b][c][d]+B[a][b][c][e]+B[a][b][d][e]+B[a][c][d][e]+B[b][c][d][e])&1))*even5=true; }
 return s; }
// Canonical form: LARGEST tuple, rows compared from last to first, over all frames
// (root, neighbour, direction). Optionally all maps attaining it.
struct Frame{ uint8_t to[13]; bool rev; };
static Key canon(const Sys&x,vector<Frame>*fr=nullptr){ int n=x.n; Key best; best.fill(0); bool have=false; uint8_t p[13][13]; posn(x,p); if(fr)fr->clear();
 for(int dir=0;dir<2;dir++)for(int root=0;root<n;root++)for(int q=0;q<n-1;q++){ Frame f; f.rev=dir; f.to[root]=0; uint8_t inv[13]; inv[0]=root;
   for(int j=0;j<n-1;j++){ int w=x.r[root][ dir? (q-j+n-1)%(n-1):(q+j)%(n-1)]; f.to[w]=j+1; inv[j+1]=w; }
   Key k; k.fill(0); int cmp=have?0:1; for(int nr=n-1;nr>=0;nr--){ int v=inv[nr]; int least=nr==0?1:0; int s=p[v][inv[least]]; u64 w=0; for(int j=0;j<n-1;j++)w=w<<4|f.to[x.r[v][ dir?(s-j+n-1)%(n-1):(s+j)%(n-1)]]; k[nr]=w; if(cmp==0){ if(w<best[nr]){cmp=-1;break;} if(w>best[nr])cmp=1; } }
   if(cmp<0)continue; if(cmp>0){best=k;have=true;if(fr)fr->clear();} if(fr)fr->push_back(f); }
 return best; }
static Sys unkey(const Key&k,int n){ Sys x; x.n=n; for(int i=0;i<n;i++)for(int j=0;j<n-1;j++)x.r[i][j]=(k[i]>>(4*(n-2-j)))&15; return x; }
static Sys drop(const Sys&x,int t){ Sys y; y.n=x.n-1; int a=0; for(int i=0;i<x.n;i++)if(i!=t){int b=0; for(int j=0;j<x.n-1;j++){int w=x.r[i][j]; if(w!=t)y.r[a][b++]=w-(w>t);} a++;} return y; }
static Sys carry(const Sys&x,const Frame&f){ Sys y; y.n=x.n; for(int i=0;i<x.n;i++)for(int j=0;j<x.n-1;j++)y.r[f.to[i]][f.rev?x.n-2-j:j]=f.to[x.r[i][j]]; return y; }
struct KH{ size_t operator()(const Key&k)const{ u64 h=0x9e3779b97f4a7c15ull; for(u64 v:k){h^=v;h*=0xff51afd7ed558ccdull;h^=h>>32;} return h; } };
static vector<Sys> load(const string&f){ ifstream i(f); if(!i){cerr<<"cannot open "<<f<<"\n";exit(2);} vector<Sys>v; string s; while(getline(i,s)){Sys x; if(parse(s,x))v.push_back(x);} return v; }
