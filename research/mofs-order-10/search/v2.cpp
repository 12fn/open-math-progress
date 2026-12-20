#include <bits/stdc++.h>
#include <arm_neon.h>
using namespace std;
using B=unsigned;
using A=array<int,20>;
using S=array<B,4>;
using V=vector<S>;
A X[17];
int bit(B x){return __builtin_popcount(x);}
B shift(B x,int s){
 B z=0;
 for(int i=0;i<25;i++) z|=(x>>i&1)<<(((i/5+s)%5)*5+(i%5+s)%5);
 return z;
}
B table[2][8192];
B trans(B x){return table[0][x&8191]|table[1][x>>13];}
S T(S x){return {trans(x[0]),trans(x[2]),trans(x[1]),trans(x[3])};}
S sh(S x,int k){for(B &y:x)y=shift(y,k);return x;}
inline bool orth(const S&x,const S&y){
 auto u=vld1q_u8((const uint8_t*)x.data()),v=vld1q_u8((const uint8_t*)y.data());
 return vaddvq_u8(vcntq_u8(veorq_u8(u,v)))==50;
}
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
V generate(const A &a){
 vector<array<B,4>> blocks[4];
 int counts[20];
 for(int i=0;i<20;i++)counts[i]=(5-a[i])/2;
 for(int i=0;i<4;i++)gen(0,0,0,0,counts+5*i,blocks[i]);
 const B mask=5*011111;
 vector<array<B,4>> hor[32768],ver[32768];
 unordered_map<long,vector<B>> both;
 for(auto y:blocks[1])hor[mask-y[0]].push_back(y);
 for(auto y:blocks[2])ver[mask-y[1]].push_back(y);
 for(auto y:blocks[3])both[(long(y[0])<<20)+(y[1]<<5)+y[3]].push_back(y[2]);
 V ans;
 for(auto x:blocks[0]){
  int k=1;
  for(;k<5;k++)if(x[2]>shift(x[2],k))break;
  if(k<5)continue;
  auto &ys=hor[x[0]],&ws=ver[x[1]];
  for(auto y:ys)for(auto w:ws){
   int a=50-x[3]-y[3]-w[3];
   if(a<0||a>20)continue;
   auto it=both.find((long(mask-w[0])<<20)+((mask-y[1])<<5)+a);
   if(it==both.end())continue;
   for(auto v:it->second){
    S z={x[2],y[2],w[2],v},t=T(z);
    if(orth(z,t)&&orth(z,sh(t,1)))ans.push_back(z);
   }
  }
 }
 return ans;
}
int rank5(int n){return (n%5+5)%5;}
int moment(S x,A a){
 int s=0;
 for(int i=0;i<4;i++)for(int j=0;j<25;j++)if(x[i]>>j&1)s+=a[i*5+(j%5-j/5+5)%5]*(j/5);
 return rank5(s);
}
A rev(A a){
 A b;
 for(int i=0;i<4;i++)for(int j=0;j<5;j++)b[i*5+j]=a[(i/2+i%2*2)*5+(5-j)%5];
 return b;
}
int key(const S&x,const A &a){
 int d=0;auto b=rev(a);
 for(int i=0;i<4;i++) for(int j=0;j<25;j++)if(x[i]>>j&1)d+=b[i*5+(j%5-j/5+5)%5]*(j%5-j/5+5)%5;
 return moment(x,a)+5*rank5(moment(x,rev(a))+3*d);
}
struct Orbit{
 S v[8];
 Orbit(S a){
   S b=T(a);
   for(int i=0;i<4;i++)v[i]=sh(a,i),v[4+i]=sh(b,i);
 }
 inline bool match(const S &s)const{
   for(const S &x:v)if(!orth(x,s))return false;
   return true;
 }
};
struct Set{
 V l[25];
 void add(V &v,A a){
  for(S s:v)l[key(s,a)].push_back(s);
 }
};
int first[]={615185,596163,202281,789797,119078,562520,102036,567850,667828,673350,400146,207180,182385,173443,337010,307781,278664};
S baseSq[17];
A add(int i,int j,int d){
 A a;
 for(int k=0;k<20;k++)a[k]=2*X[i][k]+d*X[j][k];
 return a;
}
void dump(V v){
 for(int i=8;i<17;i++)out(baseSq[i]);
 for(auto x:v)for(int k=0;k<5;k++)out(sh(x,k)),out(sh(T(x),k));
 fflush(stdout);
}
int main(int argc,char **argv){
 for(int i=0;i<25;i++)for(int j=0;j<8192;j++)if(j>>(i%13)&1)table[i/13][j]|=1<<((i%5)*5+i/5);
 for(int i=0;i<17;i++)for(int j=0;j<20;j++){
  int u=(first[i]>>j&1)^(j/5==1||j/5==2);
  X[i][j]=1-2*u;
  for(int k=0;k<5;k++)baseSq[i][j/5]|=u<<(k*5+(j%5+k)%5);
 }
 A P[4]={add(0,2,1),add(2,0,-1),add(6,4,-1),add(4,6,1)};
 V W[4];
 int num=argc>=2?atoi(argv[1]):3;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<num;i++){
  W[i]=generate(P[i]);
  fprintf(stderr,"list %d %zu\n",i,W[i].size());
 }
 auto start=chrono::steady_clock::now();
 Set B,C;
 B.add(W[1],P[0]);C.add(W[2],P[0]);
 long long e=0,f=0;
 mt19937 gen(123);shuffle(W[0].begin(),W[0].end(),gen);
 #pragma omp parallel for schedule(dynamic,100) reduction(+:e,f)
 for(int i=0;i<(int)W[0].size();i++){
   auto a=W[0][i];Orbit A0(a);
   int kb=key(a,P[1]),kc=key(a,P[2]);
   V l;
   for(const S &b:B.l[kb])if(A0.match(b)){
    int kb2=key(b,P[2]);
    if(kb2%5==(2*kc)%5 && kb2/5==(2*(kc/5))%5)l.push_back(b);
   }
   e+=l.size();
   if(l.size())for(const S &c:C.l[kc])if(A0.match(c)){
    ++f;Orbit O(c);
    for(auto &b:l)if(O.match(b)){
     #pragma omp critical
     {cerr<<"found "<<i<<"\n";dump({a,b,c});exit(0);}
    }
   }
   if(i%20000==0)fprintf(stderr,"%d %.1f edges %lld %lld\n",i,chrono::duration<double>(chrono::steady_clock::now()-start).count(),e,f);
 }
 cerr<<e<<" "<<f<<"\n";
}
