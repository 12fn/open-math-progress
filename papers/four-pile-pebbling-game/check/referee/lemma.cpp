// Three-move lemma, propagation step and mirror strategy as quantifier-free Presburger statements in (A,B,C,D,k),
// and the count of accepted words against the direct game (vacuity test).
#include "dfa.h"
#include "table.h"
vector<D> pool; unordered_map<string,int> pidx; map<array<int,3>,int> opc; size_t biggest=0; int MUT=0;
typedef array<N,4> R; N K=N::var(4);
B pairedU(R x){return (eq(x[0],x[1])&eq(x[2],x[3]))|(eq(x[0],x[2])&eq(x[1],x[3]))|(eq(x[0],x[3])&eq(x[1],x[2]));}
R mv(R x,int i,int j){x[i]=x[i]-K-N(1);x[j]=x[j]+K;return x;}
B legal(R x,int i){return le(K+N(1),x[i]);}
void rep(const char*s,B b){printf("%-88s %s",s,b.empty()?"HOLDS":"FAILS");if(!b.empty()){long x[5];witness(b.id,x);printf("  e.g. (%ld,%ld,%ld,%ld) k=%ld",x[0],x[1],x[2],x[3],x[4]);}puts("");}
int main(){ R x;for(int i=0;i<4;i++)x[i]=N::var(i);
 B sorted=le(x[1],x[0])&le(x[2],x[1])&le(x[3],x[2]), kk=le(N(2),K);
 auto reach=[&](R y,bool leg){B r=B::constant(false);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)r=r|((leg?legal(y,i):B::constant(true))&pairedU(mv(y,i,j)));return r;};
 int M[3][2]={{1,0},{0,3},{1,2}};
 for(int leg=1;leg>=0;leg--){B h=sorted&kk&legal(x,1)&!pairedU(x);for(auto&m:M)h=h&reach(mv(x,m[0],m[1]),leg);rep(leg?"three-move lemma, k>=2, legal replies":"three-move lemma, k>=2, replies need not be legal",h);}
 for(int d=0;d<3;d++){B h=sorted&kk&legal(x,1)&!pairedU(x);for(int m=0;m<3;m++)if(m!=d)h=h&reach(mv(x,M[m][0],M[m][1]),1);string s="  control: lemma without move "+to_string(d+1);rep(s.c_str(),h);}
 {B h=sorted&legal(x,1)&!pairedU(x)&eq(K,N(1));for(auto&m:M)h=h&reach(mv(x,m[0],m[1]),1);rep("  control: lemma at k=1",h);}
 // propagation: total >= 8k+4, unpaired, every legal first move has a legal reply to a paired position
 N tot=x[0]+x[1]+x[2]+x[3], e=N(4);for(int i=0;i<8;i++)e=e+K;
 for(int low=0;low<2;low++){N lim=e;if(low){lim=N(0);for(int i=0;i<4;i++)lim=lim+K;lim=lim+N(1);} B h=kk&sorted&!pairedU(x)&le(lim,tot);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)h=h&(!legal(x,i)|reach(mv(x,i,j),1));
  rep(low?"  same with total >= 4k+1 only (information)":"propagation: total>=8k+4, unpaired => some move has no paired reply",h);}
 // mirror: paired, any legal move has a legal reply to paired
 B mir=B::constant(false);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)mir=mir|(pairedU(x)&legal(x,i)&!reach(mv(x,i,j),1)); rep("mirror strategy, every k>=0",mir);
 // vacuity: number of accepted words of S for fixed k
 Tab<N,B> t{K}; vector<long> tot_(64,0); for(int A=7;A>=0;A--)for(int b=min(A,7-A);b>=0;b--)for(int C=min(b,7-A-b);C>=0;C--)for(int d=min(C,7-A-b-C);d>=0;d--){int q[4]={A,b,C,d};B dom=le(N(4),K);for(int i=0;i<4;i++)dom=dom&le(x[i],K);for(int i=0;i<3;i++)if(q[i]==q[i+1])dom=dom&le(x[i+1],x[i]);
   B S=dom&t.S(q,x[0],x[1],x[2],x[3]);const D&m=pool[S.id];for(int k=0;k<64;k++){map<int,long>st{{0,1}};for(int bit=5;bit>=0;bit--){map<int,long>n;for(auto&p:st)for(int z=0;z<16;z++)n[m.t[p.first][z|((k>>bit&1)<<4)]]+=p.second;st.swap(n);}for(auto&p:st)if(m.acc[p.first])tot_[k]+=p.second;}}
 printf("accepted words (S losses, s<=7) by k:");for(int k=4;k<=26;k++)printf(" %d:%ld",k,tot_[k]);puts("");}
