// A second proof of the upper bound: the same prefix search as upper80.py, done incrementally.
// An edited word is kept as long as it is squarefree. A gap that becomes illegal stays illegal.
// Exit code 0 only if every prefix is certified and the numbers are those stated in the paper.
#include <iostream>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
const string P="01020120212012101201020121021202102010210121021201020120212012101201021202102010";
constexpr int B=6;
long long nodes=0,leaves=0,dead=0;
int depth=0;
void need(bool ok,const char* what){if(!ok){cout<<"FAILED: "<<what<<endl;exit(1);}}
// Do the available letters from position i on agree with P up to renaming?
bool match(const string& w,int i){
 int m=min(int(w.size())-i,80);
 if(m<2)return true;
 char code[3];
 int x=w[i]-'0',y=w[i+1]-'0';
 code[x]='0';code[y]='1';code[3-x-y]='2';
 for(int j=2;j<m;j++)if(code[w[i+j]-'0']!=P[j])return false;
 return true;
}
bool goodEnd(const string& w){
 int n=w.size();
 for(int p=1;2*p<=n;p++)if(w.compare(n-p,p,w,n-2*p,p)==0)return false;
 return true;
}
struct Edit{int gap; string word;};
void dfs(const string& w,const vector<Edit>& live){
 int n=w.size();
 ++nodes;depth=max(depth,n);
 if(n>B+1){
  int score=(n>=B+80&&match(w,B))?-6:0;
  size_t k=0;
  for(int i=B+1;i<n;i++){
   if(k<live.size()&&live[k].gap==i){score+=45;k++;}
   score-=11;
   if(score+(match(w,i)?6:0)<=0){++leaves;return;}
  }
 }
 need(n<169,"every word of length 169 is certified");
 bool child=false;
 for(char c:string("012")){
  if(!goodEnd(w+c))continue;
  child=true;
  vector<Edit> next;
  for(auto &e:live)if(goodEnd(e.word+c))next.push_back({e.gap,e.word+c});
  if(n>B){
   char x='0'+'1'+'2'-w.back()-c;
   if(goodEnd(w+x)&&goodEnd(w+x+c))next.push_back({n,w+x+c});
  }
  dfs(w+c,next);
 }
 if(!child)++dead;
}
int main(){
 need(P.size()==80,"pattern length");
 dfs("01",{});
 cout<<"prefix search: nodes "<<nodes<<", certified "<<leaves<<", no child "<<dead<<", maximum word length "<<depth<<endl;
 need(nodes==5318&&leaves==1333&&dead==38&&depth==169,"the numbers stated in the paper");
}
