// Period r-2 test: start with a long run of least period p=r-2 (length A), then a wrong letter, and extend right by randomized DFS avoiding both patterns.
// By the proof of Lemma 13, a word avoiding both patterns that contains such a run of length >= T has length <= A+1+(pk-1). Reports the longest reached.
#include "chk.hpp"
int K,R;string w;mt19937 g(9);
bool bad(){int n=w.size();const char*c=w.data();for(int d=1;d*K<=n;d++)if(!memcmp(c+n-d*K,c+n-d*K+d,d*(K-1)))return true;
 for(int b=1;b*R<=n;b++){bool dis=true;int s=n-b*R;for(int i=R-1;i>=0&&dis;i--)for(int j=i-1;j>=0;j--)if(!memcmp(c+s+i*b,c+s+j*b,b)){dis=false;break;}if(dis)return true;}return false;}
int main(){for(int r:{4,5,6})for(int k:{60,150,220}){R=r;K=k;int p=r-2;size_t best=0;int over=0,runs=0;for(int it=0;it<60;it++){string c;while(true){c="";for(int i=0;i<p;i++)c+='0'+g()%2;bool pr=true;for(int i=1;i<p;i++)if(c.substr(i)+c.substr(0,i)==c)pr=false;if(pr)break;}
   int A=min<int>(p*k-1,2*r*r*r+10+g()%(p*k));if(A<2*r*r*r)continue;runs++;w="";bool ok=true;for(int i=0;i<A;i++)w+=c[i%p];w+=(c[A%p]^1);if(bad())continue;
   // DFS
   int base=w.size();vector<char>first;long nodes=0;size_t mb=w.size();
   while(nodes<6000){nodes++;int n=w.size();char pred=(n>base+p&&g()%50)?w[n-p]:'0'+g()%2;w+=pred;first.push_back(1);while(bad()){while(first.size()&&first.back()==0){first.pop_back();w.pop_back();}if(first.empty()){nodes=1e9;break;}first.back()=0;w.back()^=1;}mb=max(mb,w.size());}
   if((int)mb>A+1+p*k-1)over++;best=max(best,mb);}
  printf("r=%d p=%d k=%d runs=%d longest=%zu, 2pk=%d, over the bound: %d\n",r,p,k,runs,best,2*p*k,over);fflush(stdout);}}
