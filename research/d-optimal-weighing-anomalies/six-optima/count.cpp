// Standalone labelled count. No input and no dependency on search code.
// Labels 0..15 are leaves, 16..23 their parents, 24..27 grandparents,
// 28,29 roots. The other vertices have arbitrary distinct labels >=30.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
using Word=uint64_t;
Word bit(int i){return Word(1)<<i;}
int size_of(Word set){return __builtin_popcountll(set);}
int pop(Word &set){
 int i=__builtin_ctzll(set);
 set &= set-1;
 return i;
}
Word neighbors[40];
void link_pair(int i,int j){neighbors[i]|=bit(j);neighbors[j]|=bit(i);}
void erase_pair(int i,int j){neighbors[i]&=~bit(j);neighbors[j]&=~bit(i);}
Word ball(int x,int radius){
 Word all=bit(x),layer=all;
 while(radius--){
  Word reach=0;
  while(layer)reach|=neighbors[pop(layer)];
  layer=reach&~all;
  all|=layer;
 }
 return all;
}
int N;
void accumulate_product(Word &sum,Word a,Word b){
 if(b && a>(~Word(0)-sum)/b)throw "overflow";
 sum+=a*b;
}
Word choose[11][4];
// At a node, assigned vertices are 0..b-1. Open contains all vertices
// below target degree, including all fresh vertices.
Word fill_graph(Word open,int b){
 if(!open)return 1;
 Word active=open&(bit(b)-1);
 if(!active)return 0; // would need a separate component
 int score=100,v=-1,need=0;
 Word options=0;
 while(active){
  int u=pop(active),r=3-size_of(neighbors[u]);
  Word possible=open&~ball(u,6);
  if(u<16)possible&=~(bit(30)-1);
  int spare=size_of(possible)-r;
  if(spare<0)return 0;
  if(spare<score){score=spare;v=u;need=r;options=possible&(bit(b)-1);}
 }
 // v already has an edge, so at most two new neighbors.
 assert(need==1 || need==2);
 Word result=0;
 open^=bit(v);
 // Zero, one or two old choices, then take the indicated number of fresh ones.
 for(int fresh=0;fresh<=min(N-b,need);fresh++){
  Word pool=options;
  int old=need-fresh;
  do{
   if(old && !pool)break;
   int i=old?pop(pool):b;
   Word rest=old==2 ? pool&~ball(i,5) : 0;
   do{
    if(old==2 && !rest)break;
    int j=old==2 ? pop(rest) : b+(old==0);
    Word left=open;
    link_pair(v,i);
    if(size_of(neighbors[i])==3)left^=bit(i);
    if(need==2){
     link_pair(v,j);
     if(size_of(neighbors[j])==3)left^=bit(j);
    }
    accumulate_product(result,choose[N-b][fresh],fill_graph(left,b+fresh));
    if(need==2)erase_pair(v,j);
    erase_pair(v,i);
   }while(rest);
  }while(old && pool);
 }
 return result;
}
// Enumerate row prefixes, keeping only the largest in their orbit.
int rows[8],perm[128][256];
void prepare(){
 for(int i=0;i<=10;i++){
  choose[i][0]=1;
  for(int j=1;j<=min(i,3);j++)choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
 }
 for(int k=0;k<128;k++)for(int m=0;m<256;m++){
  int x=m;
  for(int len=1,step=k;len<=4;len*=2)
   for(int start=0;start<8;start+=2*len,step>>=1)if(step&1){
    int lo=(1<<len)-1;
    int delta=((x>>start)^(x>>(start+len)))&lo;
    x^=(delta<<start)|(delta<<(start+len));
   }
  perm[k][m]=x;
 }
}
// Maximize within a complete subtree. Equivalent child words permit a flip.
Word maxword(int offset,int len,int k,int &ways){
 if(len==1)return perm[k][rows[offset]];
 Word a=maxword(offset,len/2,k,ways),c=maxword(offset+len/2,len/2,k,ways);
 if(a==c)ways*=2;
 return (max(a,c)<<(4*len))|min(a,c);
}
int stabilizer(int depth){
 Word actual=0;
 for(int i=0;i<depth;i++)actual=(actual<<8)|rows[i];
 int count=0;
 for(int k=0;k<128;k++){
  int ways=1,offset=0;
  Word best=0;
  for(int block=8;block;block/=2)if(depth&block){
   Word z=maxword(offset,block,k,ways);
   best=block==8?z:(best<<(block*8))|z;
   offset+=block;
  }
  if(best>actual)return 0;
  if(best==actual)count+=ways;
 }
 return count;
}
Word total[41][17];
void prefix(int depth,int edges){
 for(int m=0;m<256;m++){
  if(size_of(m)>2)continue;
  rows[depth]=m;
  int stab=stabilizer(depth+1);
  if(!stab)continue;
  Word added=0,todo=Word(m)<<8;
  while(todo){
   int j=pop(todo);
   if(size_of(neighbors[j])==3 || (ball(j,6)&bit(depth)))break;
   link_pair(depth,j);
   added|=bit(j);
  }
  if(added==(Word(m)<<8)){
   int e=edges+size_of(m);
   if(depth<7)prefix(depth+1,e);
   else{
    assert(16384%stab==0);
    for(N=34;N<=40;N+=2){
     if(32-2*e>3*(N-30))continue;
     Word open=bit(N)-bit(30);
     for(int i=0;i<16;i++)if(size_of(neighbors[i])<3)open|=bit(i);
     accumulate_product(total[N][e],16384/stab,fill_graph(open,30));
    }
   }
  }
  while(added)erase_pair(depth,pop(added));
 }
}
int main(){
 prepare();
 for(int i=0;i<28;i++)link_pair(i,16+i/2);
 link_pair(28,29);
 prefix(0,0);
 for(int n=34;n<=40;n+=2){
  cout<<n;
  for(auto x:total[n])cout<<" "<<x;
  cout<<"\n";
 }
}
