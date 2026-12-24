// adversarial long words for r=5,6: concatenations of periodic pieces (least period 1..5) with piece length up to p*k-1; report longest avoider found
// and check long random/adversarial words above the claimed thresholds always contain a pattern.
#include "chk.hpp"
mt19937 g(5);
string piece(int p,int len){string c;while(true){c="";for(int i=0;i<p;i++)c+='0'+g()%2;bool pr=true;for(int i=1;i<p;i++)if(c.substr(i)+c.substr(0,i)==c)pr=false;if(pr)break;}string s;for(int i=0;i<len;i++)s+=c[i%p];return s;}
bool avoid(const string&w,int k,int r){Chk c(w);return !c.power(k)&&!c.anti(r);}
int longestprefix(const string&w,int k,int r){int lo=0,hi=w.size();while(lo<hi){int m=(lo+hi+1)/2;if(avoid(w.substr(0,m),k,r))lo=m;else hi=m-1;}return lo;}
int main(){
 for(int r:{5,6})for(int k:{12,16,20}){size_t best=0;string bw;vector<string>pool={""};
  for(int it=0;it<6000;it++){string w=pool[g()%pool.size()];if(w.size()>10&&g()%3==0)w=w.substr(0,w.size()-g()%(w.size()/2));int p=r==5?1+g()%2:1+g()%4;int L=g()%3?p*k-1-g()%4:1+g()%(p*k);w+=piece(p,L);w=w.substr(0,longestprefix(w,k,r));if(g()%2)reverse(w.begin(),w.end());
   if(w.size()>best){best=w.size();bw=w;}pool.push_back(w);if(pool.size()>40){size_t mi=0;for(size_t i=0;i<pool.size();i++)if(pool[i].size()<pool[mi].size())mi=i;pool.erase(pool.begin()+mi);}}
  printf("r=%d k=%d longest avoider found %zu = %.2f k  %s\n",r,k,best,best/(double)k,bw.c_str());fflush(stdout);}
 // words at the claimed r=5 length: near-extremal four/five/six run words, and period-3/period-4 pieces, k large
 int n=0,bad=0;for(int it=0;it<40;it++){int k=3000+g()%2000;int N=6*k+18000;string w;while((int)w.size()<N){int p=it%4==0?1+g()%4:2;int len=min<long>(p*k-1,it%2?p*k-1-g()%60:k+g()%(k));w+=piece(p,len);}w=w.substr(0,N);n++;if(avoid(w,k,5)){bad++;puts("VIOLATION");}}
 printf("r=5 long words: %d tested, %d avoid\n",n,bad);
}
