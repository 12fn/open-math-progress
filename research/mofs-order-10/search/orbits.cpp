#include <array>
#include <map>
#include <unordered_map>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
using B=unsigned;
using A=array<int,20>;
using S=array<B,4>;
A X[17];
int bit(B x){return __builtin_popcount(x);}
B shift(B x,int s){
 B z=0;
 for(int i=0;i<25;i++) z|=(x>>i&1)<<(((i/5+s)%5)*5+(i%5+s)%5);
 return z;
}
B lefts[5];
void gen(int i,B x,unsigned r,unsigned c,const int* counts,vector<array<unsigned,4>>& blocks){
 if(i==5){blocks.push_back({r,c,x,(unsigned)bit(x^shift(x,1))});return;}
 for(B t=0;t<32;t++)if(bit(t)==counts[i]){
  B y=0;unsigned a=0,b=0;
  for(int k=0;k<5;k++) if(t>>k&1)y|=1<<(k*5+(k+i)%5),a+=1<<(k*3),b+=1<<((k+i)%5*3);
  gen(i+1,x+y,r+a,c+b,counts,blocks);
 }
}
void out(const S &z){
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)putchar(48+(z[i/5*2+j/5]>>(5*(i%5)+j%5)&1));putchar(10);
}
vector<S> generate(int p,int q,int d,vector<S> prev, unsigned limit){
 vector<array<B,4>> blocks[4];
 int counts[20];
 for(int i=0;i<20;i++)counts[i]=(5-(2*X[p][i]+d*X[q][i]))/2;
 for(int i=0;i<4;i++)gen(0,0,0,0,counts+5*i,blocks[i]);
 const B mask = 5*011111;
 unordered_map<int,vector<array<B,4>>> hor,ver;
 unordered_map<long,vector<B>> both;
 for(auto y:blocks[1])hor[mask-y[0]].push_back(y);
 for(auto y:blocks[2])ver[mask-y[1]].push_back(y);
 for(auto y:blocks[3])both[(long(y[0])<<20)+(y[1]<<5)+y[3]].push_back(y[2]);
 vector<S> ans;
 for(auto x:blocks[0]){
  auto &ys=hor[x[0]],&ws=ver[x[1]];
  for(auto y:ys)for(auto w:ws){
   int a=50-x[3]-y[3]-w[3];
   if(a<0||a>20)continue;
   auto it=both.find((long(mask-w[0])<<20)+((mask-y[1])<<5)+a);
   if(it==both.end())continue;
   for(auto v:it->second){
    S z={x[2],y[2],w[2],v};
    bool ok=1;
    for(auto &b:prev){
     if(bit(b[0]^z[0])+bit(b[1]^z[1])+bit(b[2]^z[2])+bit(b[3]^z[3])!=50){ok=0;break;}
    }
    if(ok){ans.push_back(z);if(ans.size()>limit)return ans;}
   }
  }
 }
 cerr<<p<<" "<<q<<" "<<d<<" size "<<ans.size()<<"\n";
 return ans;
}
int main(int argc,char **argv){
 int first[]={52452,86882,89113,107209,108822,26453,27322,38362,39725,79015,131071,127,3971,29068,46640,63555,72404,77160,115121,116238};
 S fixed[17]={};
 for(int i=0;i<17;i++) for(int j=0;j<20;j++){
  X[i][j]=1-2*(first[j]>>i&1);
  for(int k=0;k<5;k++)fixed[i][j/5]|=(first[j]>>i&1)<<(k*5+(j%5+k)%5);
 }
 vector<S> prev;bool used[17]={};
 for(int i=1;i+3<argc;i+=4){
  int p=atoi(argv[i]),q=atoi(argv[i+1]),d=atoi(argv[i+2]);
  used[p]=used[q]=true;
  auto ans=generate(p,q,d,prev,atoi(argv[i+3]));
  if(!ans.size())return 1;
  S z=ans[atoi(argv[i+3])%ans.size()];
  for(int j=0;j<5;j++){
   prev.push_back(z);
   for(B &a:z)a=shift(a,1);
  }
 }
 for(int i=0;i<17;i++)if(!used[i])out(fixed[i]);
 for(S z:prev)out(z);
}
