// Optimize a quadratic upper bound by the log determinant barrier.
// Basis from simultaneous reflections, then coordinate swap for equal parity.
#include <vector>
#include <functional>
#include <set>
#include <map>
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cstdlib>
#include <cassert>
using namespace std;
using V=vector<double>;
using Mat=vector<V>;
Mat zeros(int r,int c){return Mat(r,V(c));}
struct E{int a,b;double x;};
using Sparse=vector<E>;
using Basis=vector<vector<pair<int,double>>>;
int n,R,N,C,P,F;
struct Block{
 int d;
 vector<Sparse> A;
 Mat W; Basis bas;
 Block(Basis &u,vector<Sparse>&full){
  d=u.size();bas=u;A.resize(P);
  Basis t(N+1);
  for(int i=0;i<d;i++)for(auto [a,x]:u[i])t[a].push_back({i,x});
  for(int q=0;q<P;q++){
   auto B=zeros(d,d);
   for(auto [i,j,v]:full[q])for(auto [a,x]:t[i])for(auto [b,y]:t[j])B[a][b]+=v*x*y;
   for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(abs(B[i][j])>1e-12)A[q].push_back({i,j,B[i][j]});
  }
 }
 double factor(V&x,bool inverse){
  auto H=zeros(d,d);
  for(int q=0;q<P;q++)for(auto [i,j,a]:A[q])H[i][j]+=x[q]*a;
  double lg=0;
  for(int i=0;i<d;i++)for(int j=0;j<=i;j++){
   double a=H[i][j];
   for(int k=0;k<j;k++)a-=H[i][k]*H[j][k];
   if(i==j){
    if(!(a>0))return -1e60;
    H[i][i]=sqrt(a);lg+=log(a);
   }else H[i][j]=a/H[j][j];
  }
  if(inverse){
   Mat T=zeros(d,d);
   for(int i=0;i<d;i++){
    T[i][i]=1;
    for(int j=0;j<i;j++)for(int k=0;k<=j;k++)T[i][k]-=H[i][j]*T[j][k];
    for(double &y:T[i])y/=H[i][i];
   }
   W=zeros(d,d);
   for(int i=0;i<d;i++)for(int j=0;j<=i;j++)for(int k=0;k<=i;k++)W[j][k]+=T[i][j]*T[i][k];
  }
  return lg;
 }
 void derivatives(V&g,Mat&D){
  auto T=zeros(d,d),U=T;
  for(int q=0;q<P;q++){
   for(auto &r:T)fill(r.begin(),r.end(),0);
   for(auto &r:U)fill(r.begin(),r.end(),0);
   for(auto [i,j,a]:A[q]){
    g[q]-=W[i][j]*a;
    for(int k=0;k<d;k++)T[i][k]+=W[j][k]*a;
   }
   for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(T[i][j]){
    for(int k=0;k<d;k++)U[j][k]+=T[i][j]*W[i][k];
   }
   for(int r=0;r<=q;r++)for(auto [i,j,a]:A[r])D[q][r]+=a*U[i][j];
  }
 }
};
vector<Block> blocks;
double value(V&x,double mu,bool inv){
 double lg=0;
 for(int i=1;i<P;i++)if(i<=C||i>=F){if(x[i]<=0)return 1e60;lg+=log(x[i]);}
 for(auto &b:blocks)lg+=b.factor(x,inv);
 return x[0]/mu-lg;
}
double step(V&x,double mu){
 double old=value(x,mu,true);
 auto H=zeros(P,P);V g(P);g[0]=1/mu;
 for(auto &b:blocks)b.derivatives(g,H);
 for(int i=1;i<P;i++)if(i<=C||i>=F){g[i]-=1/x[i];H[i][i]+=1/(x[i]*x[i]);}
 V c(P);for(int j=1;j<=C;j++)c[j]=1;
 for(int i=0;i<P;i++){
  for(int j=0;j<=i;j++){
   double v=H[i][j];for(int k=0;k<j;k++)v-=H[i][k]*H[j][k];
   if(i==j){if(!(v>0)){x[0]+=.0005;for(int k=C+1;k<F;k++)x[k]+=.000001;return 1.;}H[i][i]=sqrt(v);}
   else{H[i][j]=v/H[j][j];g[i]-=H[i][j]*g[j];c[i]-=H[i][j]*c[j];}
  }
  g[i]/=H[i][i];c[i]/=H[i][i];
 }
 double a=0,h=0;
 for(int i=0;i<P;i++){a+=g[i]*c[i];h+=c[i]*c[i];}
 V z(P);double d=0;
 for(int i=P-1;i>=0;i--){
  z[i]=c[i]*(a/h)-g[i];d+=z[i]*z[i];
  for(int j=i+1;j<P;j++)z[i]-=H[j][i]*z[j];
  z[i]/=H[i][i];
 }
 if(d>1e-9){
  V y(P);
  for(double t=1;t>1e-12;t*=.5){
   for(int i=0;i<P;i++)y[i]=x[i]+t*z[i];
   double v=value(y,mu,false);
   if(v<=old-0.01*t*d){x=y;break;}
  }
 }
 return d;
}
using Cut=vector<int>; // signed one-based indices
int transform(int i,int t){
 if(i==N)return N;
 int a=i/n,b=i%n;
 if(t&1)a=n-1-a;
 if(t&2)b=n-1-b;
 if(t&4)swap(a,b);
 return a*n+b;
}
Cut moveCut(Cut v,int t){
 for(int &i:v)i=(transform(abs(i)-1,t)+1)*(i>0?1:-1);
 sort(v.begin(),v.end());
 return v;
}
Cut canonical(Cut v){
 Cut ans=v;
 for(int t=0;t<8;t++){
  Cut u=moveCut(v,t);
  ans=min(ans,u);
  for(int &i:u)i=-i;
  reverse(u.begin(),u.end());ans=min(ans,u);
 }
 return ans;
}
Sparse cutMatrix(Cut v){
 Sparse A={{N,N,1}};
 for(int t=0;t<8;t++){
  Cut w=moveCut(v,t);
  for(int i:w)for(int j:w)A.push_back({abs(i)-1,abs(j)-1,i*j>0?-.125:.125});
 }
 return A;
}
Mat primal(V &x,double mu){
 value(x,mu,true);
 Mat Y=zeros(N+1,N+1);
 for(auto &b:blocks)for(int i=0;i<b.d;i++)for(int j=0;j<b.d;j++){
  for(auto [a,u]:b.bas[i])for(auto [c,v]:b.bas[j])Y[a][c]+=mu*b.W[i][j]*u*v;
 }
 return Y;
}
vector<pair<double,Cut>> separate(Mat&Y,double eps,int it){
 map<Cut,double> sep;
 auto put=[&](Cut v,double d){
  if(d<1-eps)sep[canonical(v)]=d;
 };
 for(int i=0;i<=N;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
  double a=2*Y[i][j],b=2*Y[i][k],c=2*Y[j][k];
  if(abs(a)+abs(b)+abs(c)<2+eps)continue;
  for(int s:{1,-1})for(int t:{1,-1}){
   double d=3+a*s+b*t+c*s*t;
   if(d<1-eps)put({i+1,s*(j+1),t*(k+1)},d);
  }
 }
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)
 for(int w=1;w<=5&&a+w<=n;w++)for(int h=1;h<=5&&b+h<=n;h++){
   Cut z;
   double d=0,r=0;
   for(int i=a;i<a+w;i++)for(int j=b;j<b+h;j++){
    int p=i*n+j;
    d++;for(int q:z)d+=2*Y[p][q-1];
    r+=Y[p][N];z.push_back(p+1);
   }
   int t=1-(w*h%2);t+=2*lround((r-t)/2.);
   for(int j=0;j<abs(t);j++)z.push_back((t>0?-1:1)*(N+1));
   if(z.size()>1)put(z,d+t*t-2*r*t);
 }

 // Enumerate short integer vectors on small patches of the primal matrix.
 int size=5;
 for(int t=0;t<3;t++){
 int w=t==0?size:t==1?4:2,h=t==0?size:t==1?8:12;
 if(it<3||n<h)continue;
 for(int a=0;a<=(n-w)/2;a++)for(int b=0;b<=(n-h)/2;b++){
  if(w==h&&b>a)continue;
  vector<int> I={N};
  for(int i=0;i<w;i++)for(int j=0;j<h;j++)I.push_back((a+i)*n+b+j);
  int d=I.size();
  Mat H=zeros(d,d);
  for(int i=0;i<d;i++)for(int j=0;j<=i;j++){
   double z=Y[I[i]][I[j]];
   if(i==j)z+=i?.013:.0001;
   for(int k=0;k<j;k++)z-=H[i][k]*H[j][k];
   H[i][j]=(i==j)?sqrt(max(z,.0001)):z/H[j][j];
  }
  vector<int> v(d);int calls=0;
  function<void(int,double,int,double)> rec=[&](int i,double lim,int norm,double reg){
   if(++calls>90000)return;
   double a=0;
   for(int j=i+1;j<d;j++)a+=H[j][i]*v[j];
   int lo=ceil((-sqrt(lim)-a)/H[i][i]),hi=floor((sqrt(lim)-a)/H[i][i]);
   if(norm==0)lo=max(0,lo);
   for(int u=lo;u<=hi;u++){
    double z=a+u*H[i][i],r=lim-z*z;
    if(r<0)continue;
    v[i]=u;
    double rg=reg+u*u*(i?.013:.0001);
    if(i>0)rec(i-1,r,norm+abs(u),rg);
    else if((norm+abs(u))%2==1&&norm+abs(u)>3&&1.03-r-rg<1-eps){
     Cut c;
     for(int j=0;j<d;j++)for(int k=0;k<abs(v[j]);k++)c.push_back((I[j]+1)*(v[j]>0?1:-1));
     put(c,1.03-r-rg);
    }
   }
  };
  rec(d-1,1.03,0,0);
 }
 }
 vector<pair<double,Cut>> out;
 for(auto [v,d]:sep){
  int diameter=0;
  for(int i:v)for(int j:v){
   int a=abs(i)-1,b=abs(j)-1;
   if(a<N&&b<N)diameter=max(diameter,abs(a/n-b/n)+abs(a%n-b%n));
  }
  double penalty=v.size()>3?.6+.037*v.size():abs(v[0])==N+1?.94+0.03*diameter:1.+0.05*diameter;
  out.push_back({1-(1-d)/penalty,v});
 }
 sort(out.begin(),out.end());return out;
}
int main(int argc,char **argv){
 n=atoi(argv[1]); R=atoi(argv[2]);N=n*n;int m=(n+1)/2;
 vector<pair<int,int>> orb(1);
 for(int i=1;i<=R;i++)for(int j=0;j<=min(i,R-i);j++)orb.push_back({i,j});
 C=orb.size()-1;
 for(int i=0;i<m;i++)for(int j=0;j<=i;j++)orb.push_back({i,j});
 F=P=orb.size();
 vector<Sparse> full(P);
 full[0].push_back({N,N,1});
 for(int q=1;q<=C;q++){
  auto [r,s]=orb[q];int mul=s==0||s==r?2:4;
  vector<int> deg(N);int e=0;
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){
   int a=abs(i/n-j/n),b=abs(i%n-j%n);
   if(max(a,b)==r&&min(a,b)==s){
    full[q].push_back({i,j,1./(8*mul)});deg[i]++;e++;
   }
  }
  for(int i=0;i<N;i++){
    double t=deg[i]/(8.*mul)-.25;
    full[q].push_back({i,N,t});full[q].push_back({N,i,t});
  }
  full[q].push_back({N,N,e/(8.*mul)-N*.5});
 }
 for(int q=C+1;q<P;q++){
  auto [r,s]=orb[q];
  for(int i=0;i<N;i++){
   int a=min(i/n,n-1-i/n),b=min(i%n,n-1-i%n);
   if(max(a,b)==r&&min(a,b)==s){full[q].push_back({i,i,1});full[q].push_back({N,N,-1});}
  }
 }
 for(int h:{1,-1})for(int v:{1,-1})for(int sig:{1,-1}){
  if(h!=v&&sig<0)continue;
  Basis u;
  if(h==1&&v==1&&sig==1)u.push_back({{N,1}});
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){
   if(h==v&&(i<j||(i==j&&sig<0)))continue;
   V x(N);
   auto add=[&](int r,int c,int f){
    for(int a=0;a<2;a++)for(int b=0;b<2;b++)
     x[(a?n-1-r:r)*n+(b?n-1-c:c)]+=f*(a?h:1)*(b?v:1);
   };
   add(i,j,1);if(h==v)add(j,i,sig);
   double z=0;for(double a:x)z+=a*a;
   if(z>0){
    u.emplace_back();
    for(int k=0;k<N;k++)if(x[k]!=0)u.back().push_back({k,x[k]/sqrt(z)});
   }
  }
  blocks.emplace_back(u,full);
 }
 V x(P,.3);x[0]=2*N;
 for(int i=1;i<=C;i++)x[i]=1./C;

 double target=argc>3?atof(argv[3]):0;
 int iterations=argc>4?atoi(argv[4]):10, batch=argc>5?atoi(argv[5]):40;
 double finalmu=argc>6?atof(argv[6]):1e-6;
 vector<Cut> cuts;
 auto save=[&](){
 for(int i=0;i<F;i++)printf("%c %d %d %.14f\n",i?(i<=C?'L':'B'):'U',orb[i].first,orb[i].second,x[i]);
 for(int i=F;i<P;i++){
  printf("C %.14f",x[i]);for(int z:cuts[i-F])printf(" %d",z);
  printf("\n");
 }
fflush(stdout);};
 for(int it=0;it<=iterations;it++){
  
  double mu=it?0.0002:.2;
  for(;;mu=max(finalmu,mu*.25)){
   int k=0;
   for(;k<60;k++)if(step(x,mu)<1e-6)break;
   if(mu==finalmu)break;
  }
  fprintf(stderr,"it %d U %.9f cuts %d\n",it,x[0],P-F);fflush(stderr);
  if(x[0]<target||it==iterations)break; if(it%5==0)save();
  Mat Y=primal(x,mu);
  auto a=separate(Y,0.005,it);
  if(a.empty())break;
  fprintf(stderr,"viol %zu min %.6f\n",a.size(),a[0].first);
  int k=F;int removed=0;
  for(int i=F;i<P;i++)if(x[i]>(it<17?0.00012:0.000065)){
    cuts[k-F]=cuts[i-F];full[k]=full[i];x[k]=x[i];k++;
  }else removed++;
  full.resize(k);cuts.resize(k-F);x.resize(k);
  for(int i=0;i<min(it<20?batch:batch/2,int(a.size()));i++){
   cuts.push_back(a[i].second);
   full.push_back(cutMatrix(cuts.back()));
  }
  P=full.size();
  vector<Basis> bb;for(auto &b:blocks)bb.push_back(b.bas);
  blocks.clear();for(auto &u:bb)blocks.emplace_back(u,full);
  int old=x.size();x.resize(P,mu);
  for(int i=0;i<P;i++){
    double t=i==0?N:i<=C?1./C:i<F?.3:0.;
    x[i]=.999*x[i]+.001*t;
  }
  while(value(x,mu,false)>1e30)for(int j=old;j<P;j++)x[j]*=.5;
 }
 for(int i=0;i<F;i++)printf("%c %d %d %.14f\n",i?(i<=C?'L':'B'):'U',orb[i].first,orb[i].second,x[i]);
 for(int i=F;i<P;i++){
  printf("C %.14f",x[i]);for(int z:cuts[i-F])printf(" %d",z);
  printf("\n");
 }
}
