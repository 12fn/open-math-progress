// Referee's builder: carries out Proposition 2 with literal cuts and walks the finished circle, counting on the fly. No circle is stored.
// usage: circle job dir   dir holds v.u16 (circle of order v, uint16) for group sizes that are no row order; rows for small orders are read from dir too
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <cstdint>
using namespace std; typedef vector<int> V; typedef vector<uint16_t> W16;
static int rd(FILE*h){int x;if(fscanf(h,"%d",&x)!=1){puts("read error");exit(2);}return x;}
#define NEED(c) if(!(c)){printf("FAILED REQUIREMENT line %d: %s\n",__LINE__,#c);exit(3);}
struct Cut{int G,s,g[6],to;};
int main(int argc,char**argv){ FILE*h=fopen(argv[1],"r"); NEED(h); int f=rd(h),q=rd(h),k=rd(h),a=rd(h),C=rd(h); int t=f*q; long n=0;
 vector<V> id(k,V(t,-1)); vector<V> keep(k); for(int g=0;g<k;g++){int m=rd(h);for(int i=0;i<m;i++){int x=rd(h);NEED(id[g][x]<0);id[g][x]=n++;keep[g].push_back(x);}}
 V P0(f*f),P1(q*q); for(int&x:P0)x=rd(h); for(int&x:P1)x=rd(h);
 vector<V> l0(k,V(f*f)),l1(k,V(q*q)); for(auto&l:l0)for(int&x:l)x=rd(h); for(auto&l:l1)for(int&x:l)x=rd(h);
 struct Pat{int w,i,j;}; vector<vector<V>> words(k+1); vector<Pat> gen(k+1); vector<vector<Pat>> cp(k+1,vector<Pat>(C));
 for(int v=a;v<=k;v++){NEED(rd(h)==v);int m=rd(h);words[v].assign(m,V(v*(v-1)));for(auto&w:words[v])for(int&x:w)x=rd(h);auto g3=[&](Pat&p){p.w=rd(h);p.i=rd(h);p.j=rd(h);};g3(gen[v]);for(auto&p:cp[v])g3(p);}
 vector<Cut> cut(C); for(auto&c:cut){c.G=rd(h);c.s=rd(h);for(int&x:c.g)x=rd(h);c.to=rd(h);} fclose(h);
 V cutOfState(f*f,-1); for(int i=0;i<C;i++)if(!cut[i].G){NEED(cutOfState[cut[i].s]<0);cutOfState[cut[i].s]=i;}
 // group circles
 struct GC{W16 w;V nm;int mid;}; vector<GC> gc(C);
 for(int i=0;i<C;i++)if(cut[i].G){int g=cut[i].s; long r=keep[g].size(); FILE*u=fopen((string(argv[2])+"/"+to_string(r)+".u16").c_str(),"rb"); NEED(u); auto&G=gc[i]; G.w.resize(r*(r-1)); NEED(fread(G.w.data(),2,G.w.size(),u)==G.w.size()); fclose(u);
   long s=-1; for(long z=0;z+6<=(long)G.w.size()&&s<0;z++){bool ok=true;for(int x=0;x<6;x++)for(int y=0;y<x;y++)if(G.w[z+x]==G.w[z+y])ok=false;if(ok)s=z;} NEED(s>=0);
   G.nm.assign(r,-1); vector<char> us(n,0); for(int x=0;x<6;x++){int pt=id[g][cut[i].g[x]];NEED(pt>=0);G.nm[G.w[s+x]]=pt;us[pt]=1;} size_t z=0; for(int&m:G.nm)if(m<0){while(us[id[g][keep[g][z]]])z++;m=id[g][keep[g][z++]];} G.mid=s+3;}
 // counting
 size_t words64=((size_t)n*n+63)/64; vector<uint64_t> B[3]; for(auto&b:B)b.assign(words64,0); long rep=0,eq=0,len=0; int p1=-1,p2=-1,p3=-1,first[3]; long win=0; int last[6];
 auto pair=[&](int d,int x,int y){ if(x==y){eq++;return;} size_t z=(size_t)x*n+y; uint64_t m=1ull<<(z&63); uint64_t&o=B[d][z>>6]; if(o&m)rep++; o|=m; };
 auto emit=[&](int x){ if(len<3)first[len]=x; if(len>=1)pair(0,p1,x); if(len>=2)pair(1,p2,x); if(len>=3)pair(2,p3,x); last[len%6]=x; if(!win&&len>=5){bool ok=true;for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(last[i]==last[j])ok=false;if(ok)win=len-5;} p3=p2;p2=p1;p1=x;len++; };
 // a block circle at (s0,s1): names
 int nm[64]; const V*bw=0; int bi=0,bj=0,bv=0,bc=-1; long used[41]={0};
 auto load=[&](int s0,int s1){ int pt[64],sz=0,grp[64]; for(int g=0;g<k;g++){int x=id[g][l0[g][s0]+f*l1[g][s1]];if(x>=0){grp[sz]=g;pt[sz++]=x;}else NEED(g>=a);} bv=sz; used[sz]++; bc=s1==0?cutOfState[s0]:-1; const Pat&p=bc>=0?cp[sz][bc]:gen[sz]; bw=&words[sz][p.w];bi=p.i;bj=p.j; int N=sz*(sz-1);
   for(int i=0;i<sz;i++)nm[i]=-1; char u[64]={0}; auto put=[&](int letter,int g){int z=0;while(z<sz&&grp[z]!=g)z++;NEED(z<sz); if(nm[letter]>=0){NEED(nm[letter]==pt[z]);}else{NEED(!u[z]);nm[letter]=pt[z];u[z]=1;}};
   for(int x=0;x<6;x++)put((*bw)[(bi+x)%N],x); if(bc>=0)for(int x=0;x<6;x++)put((*bw)[(bj+x)%N],cut[bc].g[x]); int z=0; for(int i=0;i<sz;i++)if(nm[i]<0){while(u[z])z++;nm[i]=pt[z];u[z]=1;} };
 // walk. start: block (0,0), just after the middle of W
 int s0=0,s1=0; load(0,0); int pos=(bi+3)%(bv*(bv-1)); long total=n*(n-1); int state0=0; bool done=false; vector<char> seenGroup(C,0); long blocks=1;
 while(!done){ int N=bv*(bv-1); emit(nm[(*bw)[pos]]); if(len>total){puts("too long");return 1;} pos=pos+1==N?0:pos+1;
   if(pos==(bi+3)%N){ // left half of W finished: cross to the block P(state)
     s0=P0[s0]; if(s0==0)s1=P1[s1]; if(s0==state0&&s1==0)done=true; else {load(s0,s1);pos=(bi+3)%(bv*(bv-1));blocks++;} }
   else if(bc>=0&&pos==(bj+3)%N){ int c=cut[bc].to; while(cut[c].G){ auto&G=gc[c]; NEED(!seenGroup[c]); seenGroup[c]=1; size_t M=G.w.size(),z=G.mid; for(size_t i=0;i<M;i++){emit(G.nm[G.w[z]]);if(++z==M)z=0;} c=cut[c].to; }
     s0=cut[c].s;s1=0; load(s0,0); pos=(bj+3)%(bv*(bv-1)); }
 }
 // close up
 int z[3]={p3,p2,p1}; pair(0,z[2],first[0]); pair(1,z[1],first[0]);pair(1,z[2],first[1]); pair(2,z[0],first[0]);pair(2,z[1],first[1]);pair(2,z[2],first[2]);
 bool ok=len==total&&!rep&&!eq; printf("n=%ld t=%d*%d a=%d e=%d small groups",n,f,q,a,k-a); for(int g=a;g<k;g++)printf(" %zu",keep[g].size()); printf(" | length %ld of %ld, repeated %ld, equal %ld, blocks entered at W %ld of %ld, distinct window at %ld: %s\n",len,total,rep,eq,blocks,(long)t*t,win,ok?"ONE CIRCLE, ALL PAIRS ONCE AT 1,2,3":"FAIL"); return !ok; }
