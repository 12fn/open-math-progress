#define main basis_main
#include "basis.cpp"
#undef main
int dot(int i,int j){return 20-2*__builtin_popcount(i^j);}
int main(){
 V z={615185,596163,202281,789797},other;
 for(int i=0;i<(1<<20);i++){
  int t=__builtin_popcount(i&31);
  if(t>2||__builtin_popcount(i>>5&31)!=t||__builtin_popcount(i>>10&31)!=t||__builtin_popcount(i>>15)!=t)continue;
  other.push_back(i);
 }
 for(int i:z)other=filt(other,i);
 cerr<<other.size()<<endl;
 V r;
 int old=0;
 for(int i:other)for(int j:other)if(orth(i,j))for(int d:{1,-1}){
  int u=tr(i),v=tr(j);
  if(4*dot(i,u)+4*d*dot(i,v)+dot(j,v)!=0)continue;
  V c;
  for(auto y:other)if(2*dot(y,i)+d*dot(y,j)==0&&2*dot(y,u)+d*dot(y,v)==0)c.push_back(y);
  if(c.size()>best)expand(r,c);
  if(best>old){cerr<<"via "<<i<<" "<<j<<" "<<d<<endl;old=best;}
 }
}
