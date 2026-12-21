// Dyadic lower bounds for conditional inverse Gram forms.
#include "defs.hpp"
using I=int64_t;
constexpr I L=I(1)<<20, S=L*L;
struct Block{
 U mask;
 uint8_t v[4],e[6];
 template<class T> inline auto sum(const T *a) const{return a[v[0]]+a[v[1]]+a[v[2]]+a[v[3]];}
};
constexpr int capacity=20475;
Block rows[capacity];
int m;
int by[252][136],deg[252];
U edge[252];
struct Matrix{I v[28][28];};
Matrix mat[43];
I initial[capacity];
void init(const Graph& g){
 auto h=H(g);
 double a[28][28];
 for(int i=0;i<28;i++)for(int j=0;j<28;j++)a[i][j]=i==j?6.000001:int(h[i]>>j&1);
 for(int j=0;j<28;j++){
  if(!(a[j][j]>1e-8))break;
  double x=1./a[j][j];a[j][j]=1.;
  for(int k=0;k<28;k++)a[j][k]*=x;
  for(int i=0;i<28;i++)if(i!=j){
   double y=a[i][j];a[i][j]=0.;
   for(int k=0;k<28;k++)a[i][k]-=y*a[j][k];
  }
 }
 Matrix r,tmp;
 for(int i=0;i<28;i++)for(int j=0;j<28;j++)r.v[i][j]=isfinite(a[i][j])?llround(L*clamp(a[i][j],-2.,2.)):0;
 for(int i=0;i<28;i++)for(int j=0;j<28;j++){
  I v=6*r.v[i][j];each(k,h[j])v+=r.v[i][k];tmp.v[i][j]=v;
 }
 for(int i=0;i<28;i++)for(int j=0;j<28;j++){
  I v=L*(r.v[i][j]+r.v[j][i]);for(int k=0;k<28;k++)v-=tmp.v[i][k]*r.v[j][k];
  mat[0].v[i][j]=v;
 }
 uint8_t ix[28][28];int n=0;m=0;fill(deg,deg+252,0);
 for(int i=0;i<28;i++)each(j,h[i]&(bit(i)-1)){
  ix[i][j]=n;edge[n++]=bit(i)|bit(j);
  U r=h[i]&h[j]&(bit(j)-1);
  each(k,r)each(l,r&h[k]&(bit(k)-1)){
   Block b={bit(i)|bit(j)|bit(k)|bit(l),{uint8_t(i),uint8_t(j),uint8_t(k),uint8_t(l)},
            {ix[i][j],ix[i][k],ix[i][l],ix[j][k],ix[j][l],ix[k][l]}};
   I s=S;for(int x:b.v)s-=b.sum(mat[0].v[x]);
   if(s<0)continue;
   rows[m]=b;
   for(int e:b.e){assert(deg[e]<136);by[e][deg[e]++]=m;}
   assert(s<=4096*S);initial[m++]=s;
  }
 }
 assert(n==252);
}
constexpr I P=I(1)<<18;
struct Step{
 int z[28];
 bool build(int d,int i){
  auto& b=rows[i];auto& a=mat[d].v;
  I y[28];for(int j=0;j<28;j++)y[j]=b.sum(a[j]);
  I s=S-b.sum(y);
  if(s<0)return false;
  I q=I(sqrt(double(s+(S>>14))))+1;
  if(q*q-s>=q*q/32768+1){
   double t=1./q;
   int ok=1;
   for(int j=0;j<28;j++){
    I v=llrint(y[j]*t);
    ok&=abs(v)<=8*L && 2*abs(y[j]-v*q)<=q;
    z[j]=int(v);
   }
   if(ok)return true;
  }
  fill(z,z+28,0);return true;
 }
 void update(int d)const{
  auto& a=mat[d].v;auto& b=mat[d+1].v;
  for(int i=0;i<28;i++){
   for(int j=0;j<28;j++)b[i][j]=a[i][j]+I(z[i])*z[j];
   b[i][i]-=P;
  }
 }
};
