// finite field tables. code = base-p digits, constant term first.
#pragma once
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <numeric>
#include <random>
#include <string>
#include <map>
#include <set>
#include <array>
#include <cassert>
using namespace std;
typedef vector<int> VI;
struct GF{
  int p,e,q; VI red; // monic polynomial low coefficients
  VI lg,ex; vector<uint16_t> ad; VI ng;
  int rawmul(int a,int b)const{
    VI A(e),B(e); for(int i=0;i<e;i++){A[i]=a%p;a/=p;B[i]=b%p;b/=p;}
    VI C(2*e,0); for(int i=0;i<e;i++)for(int j=0;j<e;j++)C[i+j]=(C[i+j]+A[i]*B[j])%p;
    for(int i=2*e-1;i>=e;i--){int h=C[i];C[i]=0;for(int j=0;j<e;j++)C[i-e+j]=((C[i-e+j]-h*red[j])%p+p)%p;}
    int r=0;for(int i=e-1;i>=0;i--)r=r*p+C[i];return r;}
  bool init(int p_,VI r){p=p_;red=r;e=r.size();q=1;for(int i=0;i<e;i++)q*=p;
    ng.assign(q,0);
    ad.assign((size_t)q*q,0);
    for(int a=0;a<q;a++)for(int b=0;b<q;b++){int x=a,y=b,s=0,m=1;while(x||y){s+=m*((x%p+y%p)%p);x/=p;y/=p;m*=p;}ad[(size_t)a*q+b]=s;if(!s)ng[a]=b;}
    for(int g=(q==2?1:2);g<q;g++){ lg.assign(q,-1);ex.assign(2*q,0);int x=1,k=0;while(x&&lg[x]<0){lg[x]=k;ex[k]=x;k++;x=rawmul(x,g);} if(k==q-1&&x==1){for(int i=0;i<=q;i++)ex[q-1+i]=ex[i%(q-1)];return true;} }
    return false;}
  int add(int a,int b)const{return ad[(size_t)a*q+b];}
  int neg(int a)const{return ng[a];}
  int sub(int a,int b)const{return ad[(size_t)a*q+ng[b]];}
  int mul(int a,int b)const{return a&&b?ex[lg[a]+lg[b]]:0;}
  int inv(int a)const{assert(a);return ex[(q-1-lg[a])%(q-1)];}
  int dv(int a,int b)const{return mul(a,inv(b));}
};
// find an irreducible (field) polynomial automatically
inline GF makeGF(int q){
  int p=2;while(q%p)p++;int e=0,t=q;while(t>1){assert(t%p==0);t/=p;e++;}
  int lim=1;for(int i=0;i<e;i++)lim*=p;
  GF F; for(int c=0;c<lim;c++){VI r(e);int x=c;for(int i=0;i<e;i++){r[i]=x%p;x/=p;} if(e==1){r[0]=0;} if(e>1&&r[0]==0)continue;
    // cheap screen for small q
    if(F.init(p,r))return F; if(e==1)break;}
  fprintf(stderr,"no field %d\n",q);exit(1);
}
