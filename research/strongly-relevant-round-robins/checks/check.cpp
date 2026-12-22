// Standalone verifier for a binary schedule DAG. No search or reduction.
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <stdexcept>
#include <cstdint>
#include <algorithm>
using namespace std;
constexpr int MaxN=12;
using Word=uint32_t;
const Word leaf=UINT32_MAX;
struct Position {
 array<uint16_t,MaxN> pending{};
 array<uint8_t,MaxN> points{};
 bool operator==(const Position& other)const{
  return pending==other.pending && points==other.points;
 }
};
void require(bool b,const char *s){if(!b)throw runtime_error(s);}
int main(int argc,char **argv)try{
 bool mutual=argc==4&&string(argv[3])=="mutual";
 require(argc==3||mutual,"usage: check N file [mutual]");
 int n=stoi(argv[1]);
 require(n>=2&&n<=MaxN,"size out of range");
 ifstream in(argv[2],ios::binary);
 require(in.good(),"cannot open");
 auto byte=[&](){int v=in.get();require(v>=0,"truncated");return v;};
 auto integer=[&](){Word w=0;for(int k=0;k<32;k+=8)w|=Word(byte())<<k;return w;};
 require(integer()==Word(n),"wrong n");
 Word size=integer();
 require(size>0&&size<=25000000,"bad record count");
 vector<Position> table(size);
 vector<bool> reached(size);
 reached[0]=true;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(j!=i)table[0].pending[i]|=1<<j;
 Word ends=0;
 int bound=0,played=0;
 Word disjoint=0;
 // Files are in discovery order, so every nonroot node must already be known.
 for(Word id=0;id<size;id++){
  require(reached[id],"unreachable or out of order");
  const Position& s=table[id];
  int a=byte(),b=byte();
  require(a<n&&b<n&&(s.pending[a]&(1<<b)),"unavailable game");
  int degree[MaxN]={},m=0,twice=0,small=n;
  for(int i=0;i<n;i++){
   for(int j=0;j<n;j++)degree[i]+=(s.pending[i]>>j)&1;
   if(degree[i]){
    m++;twice+=degree[i];small=min(small,degree[i]);
   }
  }
  played=max(played,(m*(m-1)-twice)/2);
  if(s.points[a]+degree[a]<s.points[b] || s.points[b]+degree[b]<s.points[a])disjoint++;
  bound=max(bound,(m-1)*(m-2)/2-(twice/2-small));
  for(int i:{a,b}){
   bool stake=false;
   for(int j=0;j<n;j++)if(i!=j&&(!mutual||j==a||j==b)){
    int difference=int(s.points[i])-int(s.points[j]);
    if(difference+degree[i]>=0 && difference-degree[j]<=0)stake=true;
   }
   require(stake,"irrelevant participant");
  }
  for(int winner:{a,b}){
   Word dest=integer();
   int p[MaxN],used=0;
   for(int i=0;i<n;i++){
    p[i]=byte();
    require(p[i]<n&&!(used&(1<<p[i])),"invalid permutation");
    used|=1<<p[i];
   }
   Position next;
   bool games=false;
   for(int i=0;i<n;i++){
    next.points[p[i]]=s.points[i]+(winner==i);
    for(int j=0;j<n;j++){
     if((i==a&&j==b)||(i==b&&j==a))continue;
     if(s.pending[i]&(1<<j)){
      next.pending[p[i]]|=1<<p[j];
      games=true;
     }
    }
   }
   require(games==(dest!=leaf),"bad leaf");
   if(!games){ends++;continue;}
   require(dest<size,"bad pointer");
   if(reached[dest])require(table[dest]==next,"inconsistent successor");
   else{reached[dest]=true;table[dest]=next;}
  }
 }
 require(in.peek()==EOF&&!in.bad(),"trailing bytes or read failure");
 cout<<(mutual?"PASS mutual n=":"PASS n=")<<n<<" internal="<<size<<" leaf arcs="<<ends<<" max missing after removing minimum-degree active player="<<bound<<" max played among active="<<played<<" disjoint="<<disjoint<<"\n";
 return 0;
}catch(const exception& e){cerr<<"REJECT "<<e.what()<<"\n";return 1;}
