// Verify the bounds of the proper-divisor argument in proof.md.
// No external libraries. Build with g++ -O3 -std=c++17.
// All certificate values are outputs. No input is used to control a loop.
#include <algorithm>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#include <sstream>
#include <fstream>
#include <cstdlib>
using namespace std; using Z=__int128;
void require(bool b) {
 if(!b){cerr<<"Failed inequality or range check\n"; exit(2);}
}
string decimal(Z n){
 require(n>=0);
 string s;
 do{s+=char('0'+int(n%10));n/=10;}while(n);
 reverse(s.begin(),s.end());
 return s;
}
constexpr int B=120,N=13;
constexpr int sz=(B+1)*(B+1);
int id(int x,int w){return w*(B+1)+x;}
// A box of possible successor bins, and output parity code for each
// nonzero input parity. Invalid output parity has code -1.
struct Grid {
 int l,m,L,M,par[3];
 Z best(const Z* d,int p=-1)const{
  Z z=0;
  int off=0;
  if(p>=0){if(par[p]<0)return 0;off=sz*par[p];}
  for(int j=L;j<=M;j++)for(int i=l;i<=min(j,m);i++)
   z=max(z,d[id(i,j)+off]);
  return z;
 }
};
// fwd matrices [a,b; c,d] / 2, rev /1
struct Mat{int a,b,c,d;};
Mat F[]={{2,0,1,1},{1,1,0,2},{1,0,-1,2},{1,0,0,2},{0,1,2,0},{-2,1,-2,2}};
Mat I[]={{1,0,-1,2},{2,0,1,1},{-2,1,-2,2},{2,0,0,1},{2,-1,0,1},{0,1,2,0}};
// Input bins are [x,x+1) and [w,w+1). Taking bounds over this
// entire rectangle is safe. Add an integral offset before floor division.
Grid box(int x,int w,Mat f,bool rev){
 int h=rev?1:2;
 auto mn=[&](int a,int b){return (a*x+b*w+min(a,0)+min(0,b)+10*B*h)/h-10*B;};
 auto mx=[&](int a,int b){return (a*x+b*w+max(a,0)+max(b,0)+10*B*h-(a>0||b>0))/h-10*B;};
 auto [a,b,c,d]=f;
 Grid q{max(0,mn(a,b)),mx(a,b),max(rev?w:B/2,mn(c,d)),min(rev?B:w,mx(c,d)),{}};
 for(int p=1;p<=3;p++)q.par[p-1]=((p*a+(p>>1)*b)&1)+2*((p*c+(p>>1)*d)&1)-1;
 return q;
}
Grid fg[sz][6],ig[sz][6];
Z fv[2][3*sz],iv[2][sz];
long long hist[N+1][3*sz];
int mult[N+1][sz];
// Generate every sorted history through step 13, preserving repetitions.
// hist counts words, mult bounds the multiplicity for one exact endpoint.
void init(){
 vector<pair<int,int>> d={{1,2}};
 for(int h=0;h<=N;h++){
  sort(d.begin(),d.end());
  vector<pair<int,int>> e;
  for(size_t i=0,j;i<d.size();i=j){
   require(d.size()<100000000);j=i+1;while(j<d.size()&&d[i]==d[j])j++;
   auto [x,w]=d[i];int J=w*B/(2<<h),I=x*B/(2<<h);
   int u=id(I,J),p=(x%2+2*(w%2))-1;
   mult[h][u]=max(mult[h][u],int(j-i));hist[h][u+sz*p]+=j-i;
   if(h<N)for(auto [a,b,c,f]:F){
    int X=a*x+b*w,W=c*x+f*w;
    if(W>(2<<h)&&((X|W)&1))
     for(size_t l=i;l<j;l++)e.emplace_back(X,W);
   }
  }
  d.swap(e);
 }
 for(int w=B/2;w<=B;w++)for(int x=0;x<=w;x++){
  int u=id(x,w);
  for(int m=0;m<6;m++){
   fg[u][m]=box(x,w,F[m],false);
   ig[u][m]=box(x,w,I[m],true);
  }
  for(int p=0;p<3;p++)fv[0][u+sz*p]=1;
  iv[0][u]=mult[N][u];
 }
}

Z sums[3][60],peaks[3][60];
// Modes 0 and 1 use final width thresholds 1/2 and 5/6.
// Mode 2 bounds arbitrary blocks of length 30.
void run(int mode,int J){
 for(int u=0;u<sz;u++){
  for(int p=0;p<3;p++)fv[0][u+sz*p]=(u/(B+1)>=J);
  iv[0][u]=mode==2?1:mult[N][u];
 }
 for(int t=0;t<=(mode==2?30:45-N);t++){
  auto f=fv[t%2],g=fv[1-t%2],a=iv[t%2],b=iv[1-t%2];
  Z ns=0,m=0;
  for(int u=0;u<3*sz;u++)if(mode==2)ns=max(ns,f[u]);else ns+=hist[N][u]*f[u];
  for(int u=J*(B+1);u<sz;u++)m=max(m,a[u]);
  int i=mode==2?t:N+t;
  require(ns<(Z(1)<<86) && m<(Z(1)<<25));
  sums[mode][i]=ns;peaks[mode][i]=m;
  for(int w=B/2;w<=B;w++)for(int x=0;x<=w;x++){
   int u=id(x,w);
   for(int p=0;p<3;p++){
    Z s=0;
    for(auto& box:fg[u])s+=box.best(f,p);
    g[u+sz*p]=s;
   }
   Z z=0;
   for(int j=0;j<6;j+=2){
    Z s=ig[u][j].best(a),r=ig[u][j+1].best(a);
    z=max(z,j?s+r:max(s,r));
   }
   b[u]=z;
  }
 }
}

// Exact enumeration for 3 <= t <= 16. The last pullback is
// prescribed, so at each node count the two assignments of the
// unmoved coordinates, with the sign chosen for a positive difference.
long long counts[2<<16];
void visit(int x,int w,int depth){
 int v=2*w-x;
 if((v&1) && v>(2<<depth)) counts[v]+=2;
 if(depth==15)return;
 for(auto [a,b,c,d]:F){
  int X=a*x+b*w, W=c*x+d*w;
  if(W>(2<<depth)&&((X|W)&1))visit(X,W,depth+1);
 }
}
int phases(int t){return 3+2*((t+3)/4);}
string verify(){
 ostringstream out;
 visit(1,2,0);
 for(int t=3;t<=16;t++){
  long long worst=0;
  for(int p=(1<<t)+1;p<(2<<t);p+=2){
   long long w=counts[p]*(3*p>5*(1<<t)?phases(t):1);
   require(w<p-1);
   worst=max(worst,w);
  }
  out<<"exact "<<t<<" "<<worst<<'\n';
 }
 init();
 run(0,B/2);run(1,B*5/6);run(2,B/2);
 for(int mode:{0,1}){
  for(int g=0;g<N;g++)
   for(int j=(mode?5*B/6:B/2);j<=B;j++)for(int x=0;x<=j;x++)
    peaks[mode][g]=max(peaks[mode][g],Z(mult[g][id(x,j)]));
 }
 for(int t=17;t<=89;t++){
  int h=(t+1)/2,g=t-h-1;
  out<<"split "<<t;
  for(int i:{0,1}){
   Z w=0;
   if(h<=N){
    // Use the product of the two normalized widths to restrict r.
    for(int j=B/2;j<=B;j++){
     Z n=0,y=0;
     for(int x=0;x<=j;x++)for(int p=0;p<3;p++)
      n+=hist[h][id(x,j)+sz*p];
     for(int r=B/2;r<=B;r++)if(6*(r+1)*(j+1)>(3+2*i)*B*B)
      for(int x=0;x<=r;x++)y=max(y,Z(mult[g][id(x,r)]));
     w+=n*y;
    }
   }else{
    w=sums[i][h]*peaks[i][g];
   }
   w*=(t%2?2:4)*(i?phases(t):1);
   require(2*w<(Z(1)<<t)*(2+i));
   out<<" "<<decimal(w);
  }
  out<<'\n';
 }
 Z a=sums[2][30],b=peaks[2][30];
 require(3*a*b<(Z(1)<<60));
 out<<"block "<<decimal(a)<<" "<<decimal(b)<<'\n';
 return out.str();
}
int main(int argc,char**argv){
 string table=verify();
 if(argc==2 && string(argv[1])=="--emit"){cout<<table;return 0;}
 if(argc!=2){cerr<<"Give a table path or --emit\n";return 2;}
 ifstream f(argv[1],ios::binary);
 ostringstream got;got<<f.rdbuf();
 if(!f||got.str()!=table){cerr<<"Rejected divisor certificate\n";return 1;}
 cout<<"Proper-divisor bounds verified\n";
}
