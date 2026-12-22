// Referee's independent enumeration + exact minimum hitting set. Usage: sq n m mode
// mode max : maximum of p(Q), number of maximisers, classification test (odd n)
// mode hist: exact p for every placement, histogram
// mode dump: exact p for every placement, print rows + p
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u;
#ifndef W
#define W 2
#endif
struct B{u64 w[W]; B(){memset(w,0,sizeof w);} void set(int i){w[i>>6]|=1ull<<(i&63);} 
 bool hit(const B&o)const{for(int i=0;i<W;i++)if(w[i]&o.w[i])return 1;return 0;}
 bool has(int i)const{return w[i>>6]>>(i&63)&1;}
 void orr(const B&o){for(int i=0;i<W;i++)w[i]|=o.w[i];}
 int cnt()const{int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(w[i]);return c;}
 template<class F>void each(F f)const{for(int i=0;i<W;i++)for(u64 x=w[i];x;x&=x-1)f(i*64+__builtin_ctzll(x));}};
int n,m; vector<u> M; vector<vector<int>> nb; vector<vector<signed char>> mx; vector<vector<u64>> cntdp;
int sel[32]; u64 total=0,ties=0,exactcalls=0; int best=-1; map<int,u64> hist; string mode; u ex[32];
u64 predicted=0,bad=0;
int gaps(const u*r,B*g){ int G=0; auto line=[&](int y,int x,int dy,int dx){B cur; bool open=false;
   for(;y>=0&&y<n&&x>=0&&x<n;y+=dy,x+=dx){ if(r[y]>>x&1){ if(open){ g[G++]=cur; } cur=B(); open=true;} else if(open)cur.set(y*n+x);} };
 for(int i=0;i<n;i++){line(i,0,0,1);line(0,i,1,0);line(0,i,1,1);line(0,i,1,-1);if(i){line(i,0,1,1);line(i,n-1,1,-1);}} return G;}
// decide by B&B: returns min hitting set size, or >=ub if none smaller than ub
int solve(const B*g,int G,int ub){ // returns min(opt,ub)
 if(!G)return min(0,ub); if(ub<=1)return ub;
 // greedy disjoint packing by size => lower bound
 vector<int> o(G),sz(G);for(int i=0;i<G;i++){o[i]=i;sz[i]=g[i].cnt();} sort(o.begin(),o.end(),[&](int a,int b){return sz[a]<sz[b];});
 B used;int lb=0;for(int i:o)if(!g[i].hit(used)){used.orr(g[i]);lb++;}
 if(lb>=ub)return ub;
 int p=o[0]; // branch on smallest gap, squares by coverage
 vector<pair<int,int>> c; g[p].each([&](int s){int k=0;for(int i=0;i<G;i++)k+=g[i].has(s);c.push_back({-k,s});}); sort(c.begin(),c.end());
 vector<B> h(G); for(auto&q:c){int H=0;for(int i=0;i<G;i++)if(!g[i].has(q.second))h[H++]=g[i]; int v=1+solve(h.data(),H,ub-1); if(v<ub)ub=v; if(ub<=lb)break;}
 return ub;}
bool classify(const u*r){ // predicted maximiser (odd n)
 int k=(n+1)/2; vector<pair<int,int>> del; for(int y=0;y<n;y++){if(y&1){if(r[y])return 0;continue;} for(int x=0;x<n;x++){bool q=r[y]>>x&1; if(x&1){if(q)return 0;}else if(!q)del.push_back({y/2,x/2});}}
 for(auto&d:del)if(d.first&&d.second&&d.first<k-1&&d.second<k-1)return 0;
 for(auto&a:del)for(auto&b:del)if(abs(a.first-b.first)+abs(a.second-b.second)==1)return 0; return 1;}
void leaf(){ total++; u r[32]; for(int i=0;i<n;i++)r[i]=M[sel[i]]; static B g[2000],h[2000]; int G=gaps(r,g);
 B f;for(int i=0;i<G;i++){int c=g[i].cnt(); if(!c){puts("ILLEGAL");exit(1);} if(c==1)f.orr(g[i]);}
 int H=0;for(int i=0;i<G;i++)if(!g[i].hit(f))h[H++]=g[i]; int fc=f.cnt(); int p;
 if(mode=="max"){ // greedy bound first
  int need=best-fc; // want to know whether opt>=need
  int gu=0; if(need>0){ static B t[2000]; int T=H;copy(h,h+H,t); static unsigned char c[1024];
   while(T&&gu<need){ if(T+gu<need){gu+=T;T=0;break;} memset(c,0,n*n); int bs=0,bc=0; for(int i=0;i<T;i++)t[i].each([&](int s){if(++c[s]>bc){bc=c[s];bs=s;}}); if(bc==1){gu+=T;T=0;break;} int N=0;for(int i=0;i<T;i++)if(!t[i].has(bs))t[N++]=t[i]; T=N; gu++; }
   if(!T&&gu<need){ if(n&1&&classify(r)){bad++;predicted++;} return; } }
  exactcalls++; p=fc+solve(h,H,H+1);
  if(p>best){best=p;ties=0;predicted=0;bad=0;copy(r,r+n,ex);} // predicted/bad restart: rerun with seed best to finalise
  if(p==best)ties++; if(n&1){bool c=classify(r); predicted+=c; if(c!=(p==best))bad++;}
 } else { p=fc+solve(h,H,H+1); hist[p]++; if(p>best){best=p;ties=0;copy(r,r+n,ex);} if(p==best)ties++; if(mode=="dump"){for(int i=0;i<n;i++)printf("%u ",r[i]);printf("%d\n",p);} } }
void rec(int y,int q,int last){ if(y==n){if(q==m)leaf();return;}
 for(int j:nb[last]){int c=q+__builtin_popcount(M[j]); if(c>m||c+mx[n-1-y][j]<m)continue; sel[y]=j; rec(y+1,c,j);} }
int main(int a,char**v){ n=atoi(v[1]);m=atoi(v[2]);mode=v[3]; if(a>4)best=atoi(v[4]); assert(n*n<=64*W);
 for(u x=0;x<(1u<<n);x++)if(!(x&x<<1))M.push_back(x); int S=M.size(); nb.resize(S); for(int i=0;i<S;i++)for(int j=0;j<S;j++)if(!(M[i]&(M[j]|M[j]<<1|M[j]>>1)))nb[i].push_back(j);
 mx.assign(n+1,vector<signed char>(S,0)); for(int r=1;r<=n;r++)for(int i=0;i<S;i++){int b=0;for(int j:nb[i])b=max(b,__builtin_popcount(M[j])+mx[r-1][j]);mx[r][i]=b;}
 // independent placement count by transfer DP
 {vector<vector<u64>> A(S,vector<u64>(m+1,0));A[0][0]=1; for(int r=0;r<n;r++){vector<vector<u64>> Z(S,vector<u64>(m+1,0));for(int i=0;i<S;i++)for(int q=0;q<=m;q++)if(A[i][q])for(int j:nb[i]){int c=q+__builtin_popcount(M[j]);if(c<=m)Z[j][c]+=A[i][q];}A.swap(Z);} u64 s=0;for(int i=0;i<S;i++)s+=A[i][m]; fprintf(stderr,"n=%d m=%d capacity=%d dpcount=%llu\n",n,m,(int)mx[n][0],s); if(mode=="count")return 0;}
 rec(0,0,0);
 if(mode!="dump"){printf("n=%d m=%d legal=%llu max=%d maximisers=%llu exact=%llu",n,m,total,best,ties,exactcalls); if(mode=="max"&&n%2)printf(" predicted=%llu mismatches=%llu",predicted,bad); for(auto&h:hist)printf(" %d:%llu",h.first,h.second); printf("\n  ex:");for(int i=0;i<n;i++)printf(" %x",ex[i]);puts("");}
}
