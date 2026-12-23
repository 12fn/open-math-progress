// Z7: ALL preference profiles on the usable arcs (every ordered sublist for each agent), core by definition, no SAT.
// Checks: core never empty; no single-agent improvement of an object i lowers the worst core allotment of i. As no core is empty,
// every improvement is a chain of single-agent improvements, so this is the full statement.
#include "core.hpp"
#include <bitset>
int main(int argc,char**){ /* any argument: positive control, one legal cycle left out */ int n=7; vector<V> base={{0,1,2},{0,5,3,1,2},{0,1,2,3,4,5,6},{0,5,3,1,6,4,2},{0,1,6,4,5,3,2}}; set<V> F; Prof G(n);
 for(auto&c:base)for(int r=0;r<7;r++){V d;for(int x:c)d.push_back((x+r)%7);F.insert(rot(d));}
 if(argc>1)F.erase(prev(F.end()));
 vector<V> cy(F.begin(),F.end()); for(auto&c:cy)for(size_t k=0;k<c.size();k++){int a=c[k],b=c[(k+1)%c.size()];if(!count(G[a].begin(),G[a].end(),b))G[a].push_back(b);}
 vector<V> al; {Prof f=G; V z(n);iota(z.begin(),z.end(),0); function<void(size_t)> go=[&](size_t k){ if(k==cy.size()){al.push_back(z);return;} go(k+1); for(int a:cy[k])if(z[a]!=a)return; auto&c=cy[k]; for(size_t j=0;j<c.size();j++)z[c[j]]=c[(j+1)%c.size()]; go(k+1); for(int a:c)z[a]=a;}; go(0);}
 int A=al.size(),C=cy.size(); printf("legal %d allocations %d\n",C,A);
 // plus: an allocation must be acceptable; a blocking cycle must be acceptable (own object ranks after all acceptable ones, others 1e6)
 vector<vector<V>> ls(n); for(int a=0;a<n;a++){perms(G,a,ls[a]);if(ls[a].size()!=16){puts("deg");return 1;}}
 typedef bitset<768> B; if(A*C>768)return 1; static B wk[7][16],st[7][16]; static unsigned ac[7][16]; static unsigned char rz[7][16][64];
 for(int a=0;a<n;a++)for(int l=0;l<16;l++){ Prof P(n);P[a]=ls[a][l]; for(int z=0;z<A;z++){int r=rk(P,a,al[z][a]); if(r<1000)ac[a][l]|=1u<<z; rz[a][l][z]=min(r,9);
   for(int c=0;c<C;c++){int x=-1;for(size_t k=0;k<cy[c].size();k++)if(cy[c][k]==a)x=cy[c][(k+1)%cy[c].size()]; if(x<0){wk[a][l][c*A+z]=1;continue;} int q=rk(P,a,x); if(q<1000&&q<=r)wk[a][l][c*A+z]=1; if(q<r&&q<1000)st[a][l][c*A+z]=1;} } }
 size_t T=1u<<28; vector<unsigned short> w(T); atomic<long> emp(0),bad(0),pairs(0);
 #pragma omp parallel for num_threads(3) schedule(dynamic)
 for(int hi=0;hi<65536;hi++){ B W;W.set();B S;unsigned Ac=(A==32?~0u:(1u<<A)-1); int d[7]; for(int a=0;a<4;a++){d[a]=hi>>(4*a)&15;W&=wk[a][d[a]];S|=st[a][d[a]];Ac&=ac[a][d[a]];}
  for(int lo=0;lo<4096;lo++){ B X=W,Y=S;unsigned Q=Ac; for(int a=4;a<7;a++){d[a]=lo>>(4*(a-4))&15;X&=wk[a][d[a]];Y|=st[a][d[a]];Q&=ac[a][d[a]];}
   X&=Y; unsigned bl=0; for(int p=X._Find_first();p<768;p=X._Find_next(p))bl|=1u<<(p%A); Q&=~bl; if(!Q){emp++;continue;}
   int v=0; for(int a=0;a<7;a++){int m=0;for(unsigned q=Q;q;q&=q-1)m=max<int>(m,rz[a][d[a]][__builtin_ctz(q)]);v|=m<<(2*a);} w[hi|(size_t)lo<<16]=v; } }
 // improvements: agent g changes list l -> l2, where l2 = l with object i moved up or inserted
 vector<array<int,4>> im; for(int g=0;g<n;g++)for(int l=0;l<16;l++)for(int m=0;m<16;m++)if(l!=m)for(int i:G[g]){ V p=ls[g][l],q=ls[g][m]; auto f=find(q.begin(),q.end(),i);if(f==q.end())continue; auto e=find(p.begin(),p.end(),i); int pp=e==p.end()?99:e-p.begin(),qq=f-q.begin(); V p1=p,q1=q; if(e!=p.end())p1.erase(p1.begin()+pp); q1.erase(q1.begin()+qq); if(p1==q1&&qq<pp)im.push_back({g,l,m,i}); }
 printf("single-agent list improvements %zu\n",im.size());
 #pragma omp parallel for num_threads(3)
 for(size_t x=0;x<T;x++)for(auto&e:im)if((int)(x>>(4*e[0])&15)==e[1]){ size_t y=x^((size_t)(e[1]^e[2])<<(4*e[0])); pairs++; if((w[y]>>(2*e[3])&3)>(w[x]>>(2*e[3])&3))bad++; }
 printf("profiles %zu empty cores %ld improvements tested %ld RI-worst failures %ld\n",T,emp.load(),pairs.load(),bad.load()); }
