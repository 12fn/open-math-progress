// Interval transfer sampler. GMP integers only. Linux LP64 ABI.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
extern "C" {
struct Z { int alloc,size; unsigned long* d; };
void __gmpz_init(Z*), __gmpz_clear(Z*), __gmpz_set(Z*,const Z*),
     __gmpz_set_si(Z*,long), __gmpz_add(Z*,const Z*,const Z*),
     __gmpz_sub(Z*,const Z*,const Z*), __gmpz_mul(Z*,const Z*,const Z*),
     __gmpz_mul_si(Z*,const Z*,long), __gmpz_mul_2exp(Z*,const Z*,unsigned long),
     __gmpz_fdiv_q_2exp(Z*,const Z*,unsigned long),
     __gmpz_fdiv_q(Z*,const Z*,const Z*), __gmpz_sqrt(Z*,const Z*);
unsigned long __gmpz_fdiv_q_ui(Z*,const Z*,unsigned long);
int __gmpz_cmp(const Z*,const Z*), __gmpz_set_str(Z*,const char*,int);
char* __gmpz_get_str(char*,int,const Z*);
}
constexpr int bits=320;
struct I:Z {
 I(long n=0){__gmpz_init(this); if(n)__gmpz_set_si(this,n);}
 I(const I& n){__gmpz_init(this);__gmpz_set(this,&n);}
 I& operator=(const I& n){__gmpz_set(this,&n);return *this;}
 ~I(){__gmpz_clear(this);}
 I& operator+=(const I& n){__gmpz_add(this,this,&n);return *this;}
 I& operator-=(const I& n){__gmpz_sub(this,this,&n);return *this;}
 I operator-()const{ I z(*this);z.size=-z.size;return z; }
 I absval() const {I z(*this);z.size=abs(z.size);return z;}
 bool operator<(const I& b)const{return __gmpz_cmp(this,&b)<0;}
 I operator+(const I& b)const{I z;__gmpz_add(&z,this,&b);return z;}
 I operator-(const I& b)const{I z;__gmpz_sub(&z,this,&b);return z;}
 I operator*(const I& b)const{I z;__gmpz_mul(&z,this,&b);return z;}
 I operator*(long b)const{I z;__gmpz_mul_si(&z,this,b);return z;}
 I down(int n=bits)const{I z;__gmpz_fdiv_q_2exp(&z,this,n);return z;}
 I div(int n)const{I z;assert(n>0);__gmpz_fdiv_q_ui(&z,this,n);return z;}
 I root()const{I z;assert(size>0);__gmpz_sqrt(&z,this);return z;}
 I quot(const I& b)const{I z;assert(b.size>0);__gmpz_fdiv_q(&z,this,&b);return z;}
 string str()const{char b[512];assert(abs(size)<20);return __gmpz_get_str(b,10,this);}
};
I pow2(unsigned n){I z(1);__gmpz_mul_2exp(&z,&z,n);return z;}
const I U=pow2(bits), UU=U*U, unit(1);
struct B{
 I m,r; // (midpoint +- radius)/2^bits
 B(long n=0):m(U*n){}
 B(const I& a,const I& b):m(a),r(b){assert(r.size>=0);}
 I norm()const{return m.absval()+r;}
 B operator+(const B& b)const{return B(m+b.m,r+b.r);}
 B operator-(const B& b)const{return B(m-b.m,r+b.r);}
 B operator-()const{return B(-m,r);}
 B operator*(long n)const{return B(m*n,r*labs(n));}
 B div(int n)const{return B(m.div(n),r.div(n)+I(2));}
 B operator*(const B& b)const{
   return B((m*b.m).down(),(m.absval()*b.r+r*b.norm()).down()+I(2));
 }
 B& operator+=(const B& b){m+=b.m;r+=b.r;return *this;}
 static B range(I l,I h){return B(l,h-l);}
 B inv()const{return range(UU.quot(m+r),UU.quot(m-r)+unit);}
 B root()const{return range(((m-r)*U).root(),((m+r)*U).root()+unit);}
};
using P=vector<B>;
P operator*(const P& a,const P& b){
 P z(a.size()+b.size()-1);
 for(int i=0;i<int(a.size());++i)for(int j=0;j<int(b.size());++j) z[i+j]+=a[i]*b[j];
 return z;
}
P operator*(P a,B b){for(auto& x:a)x=x*b;return a;}
P operator+(P a,const P& b){
 a.resize(max(a.size(),b.size()));
 for(int i=0;i<int(b.size());++i)a[i]+=b[i];
 return a;
}
struct Mat{B v[16];};
struct H4{
 B s,r,u,v;
 void apply(Mat& y,const Mat& x) const{
  for(int i=0;i<4;++i){
   const B* p=x.v+i; B* q=y.v+i;
   q[0]+=s*p[8]+r*p[4]; q[4]+=s*p[12]-r*p[0];
   q[8]+=u*p[0]+r*p[12];q[12]+=v*p[4]-r*p[8];
  }
 }
 I norm()const{return r.norm()+max(s.norm(),max(u.norm(),v.norm()));}
};
// Mode 0 = epsilon; mode 1 = t=1/epsilon^2 with lower coordinates Y/epsilon.
#include "extra.hpp"
struct Solver{
 int mode,K; B p;
 Mat X;
 int count=0;
 void step(B l,B h,bool first,int depth=0){
  assert(depth<=80);
  B d=h-l;
  P u{first?l:h,first?d:-d};
  P w=u*u,f=P{1}+w*B(-1),m=first?f:w,g=m*m;
  B b=mode?B(1):p*p,a=mode?p:B(1);
  P D2=P{a}+(m+g)*b,Q=f*D2,G=P{1}+m*g*(b*2);
  H4 H[5];
  for(int j=0;j<=4;++j){
   B s=j==0?d:B(),r=j<=2?d*m[j]*2*(mode?B(1):p):B();
   B c=s*(b-a),e=d*b*g[j];
   H[j]={s,r,c+e*9,c-e*3};
  }
  I var,hn;
  for(int j=6;j>=1;--j)var=(var+Q[j].norm())*3;
  for(int j=4;j>=0;--j)hn=hn*3+H[j].norm();
  I low=Q[0].m-Q[0].r-var;
  if(low.size<=0 || low*U*4<hn*hn || !good(Q,8) || !good(D2,4) || !good(G,4) || U*2<u[0].norm()+variation(u) || U*4<m[0].norm()+variation(m) || U*4<f[0].norm()+variation(f) || U*4<(B(1)-m[0]).norm()+variation(m)){ // disk radius 3, generator norm <=2
    B mid=(l+h).div(2);
    if(first){step(l,mid,true,depth+1);step(mid,h,true,depth+1);}
    else{step(mid,h,false,depth+1);step(l,mid,false,depth+1);}
    return;
  }
  ++count;
  vector<Mat> A(K+1),C(K+1);
  A[0]=X;
  B inv=Q[0].inv(),s=Q[0].root().inv();
  I bound;
  for(int i=0;i<16;++i){C[0].v[i]=s*X.v[i];bound=max(bound,X.v[i].norm());}
  for(int k=1;k<=K;++k){
    Mat& x=A[k]; Mat& y=C[k];
    for(int j=0;j<min(5,k);++j){
      H[j].apply(x,C[k-1-j]); H[j].apply(y,A[k-1-j]);
    }
    for(int j=1;j<=min(6,k);++j){
      B z=Q[j]*(j-2*k);
      for(int i=0;i<16;++i)y.v[i]+=z*C[k-j].v[i].div(2);
    }
    for(int i=0;i<16;++i){
      x.v[i]=x.v[i].div(k); y.v[i]=(y.v[i]*inv).div(k);
      X.v[i]+=x.v[i];
    }
  }
  // exp(6) < 729; sum_{k>K} 3^-k=3^-K/2
  I err=bound*729;
  for(int j=0;j<K;++j)err=err.div(3);
  err+=unit;
  add_step(u,f,m,D2,Q,G,p,d,A,err,bound);
  for(auto& x:X.v)x.r+=err;
 }
 void run(){
   for(int i=0;i<16;i+=5)X.v[i]=1;
   step(0,B(4).div(5),true);
   step(0,B(3).div(5),false);
   if(mode){B s=p.root();for(auto& a:X.v)a=a*s;}
 }
};
int main(){
 init();int num;cin>>num;assert(num==68);
 for(int i=0;i<num;i++)nodes.push_back({B(readint(),I()),B(readint(),unit)});
 int mode,K;string sn,sd;
 while(cin>>mode>>K>>sn>>sd){
  assert((mode==0||mode==1)&&K>0&&K<500);
  I n,d;
  if(__gmpz_set_str(&n,sn.c_str(),10)||__gmpz_set_str(&d,sd.c_str(),10))return 1;
  Solver S;S.mode=mode;S.K=K;S.p=B((U*n).quot(d),unit);
  assert(mode==0 && S.p.norm()*10<U*11); integral={}; S.run();
  cout<<S.count;
  for(auto& x:S.X.v)cout<<" "<<x.m.str()<<" "<<x.r.str();
  for(auto& x:integral)cout<<" "<<x.m.str()<<" "<<x.r.str();
  cout<<endl;
 }
}
