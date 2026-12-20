#include <bits/stdc++.h>
using namespace std;
using B=__uint128_t;
using U=uint64_t;
struct H {
 size_t operator()(B a)const{
   U x=(U)a+__builtin_bswap64(a>>64)*1234567891234567ULL;
   x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
 }
};
int w,W;
struct tile{B mask;int tip;};
vector<tile> tiles[32]; // 5th row implicit when >=128
struct prev_t2{int level;B from;};
using tab=unordered_set<B,H>;
tab a,b;
U low;
long long nodes=0;
void cover(B s,unsigned hi){
  nodes++;
  U holes=~s&low;
  if(!holes){ b.insert((s>>W)|((B)hi<<(3*W)));return;}
  int x=__builtin_ctzll(holes);
  for(auto t:tiles[x]) if(!(s&t.mask)&&!(hi&t.tip))cover(s|t.mask,hi|t.tip);
}
void init(int m){
  W=m;low=(1ULL<<W)-1;
  for(int x=0;x<W;x++)for(int y=0;y<=1;y++)
  for(int d:{-1,1})for(int v:{0,1})for(int t:{1,3}){
    int mn=W*6,hi=0;B s=0;bool ok=true;
    for(int k=0;k<6;k++){
      int l=k==5?t:k,z=k==5?d:0;
      int X=x+(v?z:l),Y=y+(v?l:z);
      if(X<0||X>=W||Y<0||Y>=5){ok=false;break;}
      mn=min(mn,X+Y*W);
      if(Y==4)hi|=1U<<X;else s|=B(1)<<(X+Y*W);
    }
    if(ok&&mn<W) tiles[mn].push_back({s,hi});
  }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 if(atoi(argv[1])<1||atoi(argv[1])>20||atoi(argv[3])!=atoi(argv[1]))return 2;
 init(atoi(argv[1]));int d=atoi(argv[2]);w=atoi(argv[3]);
 a.insert(0);
 for(int r=0;r<d;r++){
   b.clear();nodes=0;
   B block=r<W-w?(low>>w)<<w:0;
   for(B z:a)if(!(z&block))cover(z|block,0);
   cerr<<W<<" "<<r+1<<" "<<b.size()<<" "<<nodes<<" "<<clock()*.000001<<endl;
   if(b.size()>2000000||!b.size())break;
   a.swap(b);
 }
}
