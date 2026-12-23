// Counts from the definition. usage: count n [circles]     words on standard input, one circle per line; default one circle
// OK means: the right number of circles, total length n(n-1), every ordered pair of different letters exactly once at each
// distance 1, 2, 3 around the circles, and a window of six different letters. Otherwise FAIL and exit code 1.
// Shares no code with the programs that build the circles.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int main(int argc,char**argv){
  if(argc<2)return 2;
  int n=atoi(argv[1]),want=argc>2?atoi(argv[2]):1; if(n<7)return 2;
  size_t total=(size_t)n*(n-1);
  vector<vector<int>> W(1); W[0].reserve(want==1?total:0); int ch; long x=-1;
  while((ch=getchar())!=EOF){
    if(ch>='0'&&ch<='9'){x=(x<0?0:x)*10+ch-'0'; if(x>1000000000)return 2;}
    else{ if(x>=0){W.back().push_back(x);x=-1;} if(ch=='\n'&&W.back().size())W.emplace_back(); }
  }
  if(x>=0)W.back().push_back(x);
  if(W.back().empty())W.pop_back();
  size_t L=0; for(auto&w:W)L+=w.size();
  bool ok=(int)W.size()==want&&L==total;
  for(int d=1;d<=3&&ok;d++){
    vector<unsigned char> M((size_t)n*n,0);
    for(auto&w:W)for(size_t i=0;i<w.size()&&ok;i++){
      int a=w[i],b=w[(i+d)%w.size()];
      if(a>=n||b>=n||a==b||M[(size_t)a*n+b])ok=false; else M[(size_t)a*n+b]=1;
    }
    for(int a=0;a<n&&ok;a++)for(int b=0;b<n;b++)if(M[(size_t)a*n+b]!=(a!=b)){ok=false;break;}
  }
  bool window=false;
  if(ok)for(auto&w:W)for(size_t i=0;i<w.size()&&!window;i++){
    bool all=true; for(int j=1;j<6&&all;j++)for(int k=0;k<j;k++)if(w[(i+j)%w.size()]==w[(i+k)%w.size()])all=false;
    window=all;
  }
  printf("order %d: %zu circle%s, %zu plots, %s\n",n,W.size(),W.size()==1?"":"s",L,ok&&window?"every ordered pair once at distances 1, 2 and 3: OK":"FAIL");
  return !(ok&&window);
}
