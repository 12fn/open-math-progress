#include "inc.hpp"
#include <random>
using V=vector<S>;
V orb(S z){
 V a;
 for(int i=0;i<5;i++){
   a.push_back(z);
   for(auto &x:z)x=shift(x,1);
 }
 return a;
}
inline bool compat(const S &z, const V &v){
 for(auto &b:v)if(bit(b[0]^z[0])+bit(b[1]^z[1])+bit(b[2]^z[2])+bit(b[3]^z[3])!=50)return 0;
 return 1;
}
V rem(V &l,V &o){
 V a;
 for(auto &z:l)if(compat(z,o))a.push_back(z);
 return a;
}
V L[8];
int best=0;
S baseSquares[17];
int P[]={0,1,2,6,8,10,3,5};
void dump(const V &cur){
 if(int(cur.size())<=best)return;
 best=cur.size();cerr<<"best "<<best<<"\n";
 char fname[100];sprintf(fname,"cert/cand%d",best);
 if(!freopen(fname,"w",stdout))abort();
 bool used[17]={};
 for(int i=0;i<best+(best&1);i++)used[P[i]]=true;
 for(int i=0;i<17;i++)if(!used[i])out(baseSquares[i]);
 for(auto &z:cur)for(auto &x:orb(z))out(x);
 fflush(stdout);
}
int main(int argc,char **argv){
 int first[]={52452,86882,89113,107209,108822,26453,27322,38362,39725,79015,131071,127,3971,29068,46640,63555,72404,77160,115121,116238};
 for(int i=0;i<17;i++) for(int j=0;j<20;j++){
  X[i][j]=1-2*(first[j]>>i&1);
  for(int k=0;k<5;k++)baseSquares[i][j/5]|=(first[j]>>i&1)<<(k*5+(j%5+k)%5);
 }
 int index=argc==2?atoi(argv[1]):0;
 S a=generate(0,1,1,{},index).back();
 auto O=orb(a);
 for(int i=1;i<=5;i++){
   L[i]=generate(P[i],P[i^1],(i%2)?-1:1,O,10000000);
 }
 mt19937 gen(42);
 shuffle(L[1].begin(),L[1].end(),gen);
 int t=0;
 for(auto &b:L[1]){
  V B=orb(b);
  V C=rem(L[2],B),D=rem(L[3],B),E=rem(L[4],B),F=rem(L[5],B);
  if((t++%1000)==0)cerr<<t<<" "<<C.size()<<" "<<D.size()<<" "<<E.size()<<" "<<F.size()<<"\n";
  for(auto &c:C){
   V oc=orb(c),d=rem(D,oc),e=rem(E,oc),f=rem(F,oc);
   for(auto &x:d){
    dump({a,b,c,x});
    V ox=orb(x);
    for(auto &y:e)if(compat(y,ox)){
     dump({a,b,c,x,y});
     V oy=orb(y);
     for(auto &z:f)if(compat(z,ox)&&compat(z,oy)){dump({a,b,c,x,y,z});return 0;}
    }
   }
  }
 }
}
