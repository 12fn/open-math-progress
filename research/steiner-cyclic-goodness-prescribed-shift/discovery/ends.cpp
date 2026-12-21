#include <bits/stdc++.h>
using namespace std;
using T=array<int,3>;
const int A=50;
struct R{int start,g,par,outerpar,lo[2],hi[2];T r[2];vector<int>P;};
struct O{int m;T a;};
vector<O> opts[40];int cap;vector<T>res;
bool rec(unsigned m){
 if(!m)return true;
 if(--cap<0)return false;
 int x=-1,l=1000;
 for(unsigned b=m;b;b&=b-1){
  int i=__builtin_ctz(b),n=0;
  for(auto o:opts[i])if((o.m&m)==o.m)n++;
  if(n<l)l=n,x=i;
  if(!n)return false;
 }
 for(auto o:opts[x])if((o.m&m)==o.m&&rec(o.m^m)){res.push_back(o.a);return true;}
 return false;
}
vector<R> seg(int t,int offset,int n){
 vector<R> Z;
 if(n<1 || (t-n)%2)return Z;
 for(int u=0;u<=n;u++)for(int v=0;v<=n-u;v++)
 for(int w=1;w<=n-u-v;w++)for(int b=0;b<=n-u-v-w;b++)
 for(int i=A-2;i<=A+2;i++){
  int j=(t-2-n)/2-i;
  if(j<A-2||j>A+2)continue;
  R a;int p=offset;
  auto take=[&](int g){while(g--)a.P.push_back(p++);};
  take(u);int l=p;p+=j;take(v);int h=p;p+=i;take(w);
  int r=p+i-1;p+=i;take(b);int k=p+j-1;p+=j;take(n-u-v-w-b);
  a.par=(r-h)&1;a.outerpar=(k-l)&1;
  a.r[0]={h,r,i};a.r[1]={l,k,j};
  for(int c=0;c<2;c++){
   auto [x,y,d]=a.r[c];a.hi[c]=y-x;a.lo[c]=y-x-2*d+2;
  }
  Z.push_back(a);
 }
 return Z;
}
void print(vector<T> R){cout<<"[";for(auto [x,y,z]:R)cout<<"("<<x<<","<<y<<","<<z<<"),";cout<<"]";}
void go(int mode,int b,int maxL){
 int t=4*A+b;
 for(int n=2;n<=maxL;n++){
  for(int i=1;i<2*n;i++){
   auto L=seg(t,1+mode,i),Right=seg(t,t+2+mode,2*n-i);
   for(auto&l:L)for(auto&r:Right){
    if(l.par==r.par||l.outerpar==r.outerpar)continue;
    if(l.hi[0]>=((l.par==l.outerpar)?l:r).lo[1])continue;
    if(r.hi[0]>=((r.par==l.outerpar)?l:r).lo[1])continue;
    vector<int>P=l.P;P.insert(P.end(),r.P.begin(),r.P.end());
    int ind[300];memset(ind,-1,sizeof(ind));int cnt=P.size();
    for(int p:{0,1}){
     R *a=l.par==p?&l:&r,*d=l.outerpar==p?&l:&r;
     for(int q=2+p;q<a->lo[0];q+=2)ind[q]=cnt++;
     for(int q=a->hi[0]+2;q<d->lo[1];q+=2)ind[q]=cnt++;
     for(int q=d->hi[1]+2;q<t;q+=2)ind[q]=cnt++;
    }
    assert(cnt==3*n);
    for(int a=0;a<cnt;a++)opts[a].clear();
    for(int a=0;a<2*n;a++)for(int d=a+1;d<2*n;d++){
     int x=P[a],y=P[d];
     for(int z:{y-x,4*t+1-x-y})if(z<t && ind[z]>=0){
       int q=ind[z]; O o{(1<<a)|(1<<d)|(1<<q),{x,y,z}};
       for(int h:{a,d,q})opts[h].push_back(o);
     }
    }
    res.clear();cap=150;
    if(rec((1u<<cnt)-1)){
     cout<<mode<<" "<<b<<" ";print({l.r[0],l.r[1],r.r[0],r.r[1]});cout<<" ";print(res);cout<<endl;return;
    }
   }
  }
 }
 cerr<<"fail "<<mode<<" "<<b<<endl;
}
int main(int argc,char**argv){for(int b=0;b<4;b++)go(atoi(argv[1]),b,atoi(argv[2]));}
