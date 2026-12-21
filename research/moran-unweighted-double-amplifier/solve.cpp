// Untrusted candidate generator. c++ -O3 -std=c++17 solve.cpp -o solve
#include <vector>
#include <iostream>
#include <cmath>
#include <iomanip>
#include <algorithm>
#include <numeric>
using namespace std;
using R=double;
using Vec=vector<R>;
struct Graph {
 vector<vector<int>> a;
 int node(int p=-1){ int u=a.size();a.emplace_back();if(p>=0)edge(p,u);return u;}
 void edge(int i,int j){a[i].push_back(j);a[j].push_back(i);}
 void make(int arms,int leaves,int len,int cycle){
  node(); for(int i=0;i<leaves;i++)node(0);
  for(int k=0;k<arms;k++){
    int j=0;
    for(int i=0;i<=len;i++)j=node(j);
    int t=j;
    for(int i=1;i<cycle;i++)t=node(t);
    if(cycle>=3)edge(t,j);
  }
 }
 R solve(bool bd, R scale=0,R slack=0){
  int n=a.size(), m=n*n;
  Vec w(n),rate(n), source(m),diag(m), product(m),x(m),p(m),y(m),r(m),z(m);
  auto q=[&](int v,int u){return R(6)/a[bd?u:v].size();};
  R W=0;
  for(int i=0;i<n;i++){
   w[i]=bd?R(6)/a[i].size():R(a[i].size());W+=w[i];
   for(int u:a[i])rate[i]+=q(i,u);
  }
  for(int i=0;i<n;i++){
   for(int u:a[i]){
    if(bd)source[i*n+u]+=q(i,u)*w[i];
    else for(int j:a[i])source[u*n+j]+=q(i,j);
   }
  }
  // Solve for x_ij with h_ij=w_i w_j x_ij, using the symmetric Dirichlet form
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
   int t=i*n+j; product[t]=w[i]*w[j];
   diag[t]=(rate[i]+rate[j])*product[t];
   r[t]=source[t]-slack;
   p[t]=r[t]/diag[t];
  }
  auto dot=[&](Vec& l,Vec& b){return inner_product(l.begin(),l.end(),b.begin(),R(0));};
  R rr=dot(p,r);
  for(int it=0;it<12*n+100;it++){
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int t=i*n+j;
    R s=0;
    for(int u:a[i])s+=q(i,u)*p[u*n+j];
    for(int u:a[j])s+=q(j,u)*p[i*n+u];
    y[t]=y[j*n+i]=diag[t]*p[t]-product[t]*s;
   }
   R al=rr/dot(p,y);
   for(int t=0;t<m;t++){
    x[t]+=al*p[t];r[t]-=al*y[t];
    if(diag[t])z[t]=r[t]/diag[t];
   }
   R next=dot(z,r);
   if(next<(scale?1e-32L:1e-17L))break;
   for(int t=0;t<m;t++)p[t]=z[t]+(next/rr)*p[t];
   rr=next;
  }
  R sum=0;
  for(int t=0;t<m;t++){
   R h=x[t]*product[t];
   if(scale)cout<<llround(h*scale)<<(t%n==n-1?'\n':' ');
   sum+=h;
  }
  return (sum/W-R(n-(bd?1:2))/2)/n;
 }
};
int main(int argc,char** argv){
 if(argc<5)return 1;
 int a=atoi(argv[1]),b=atoi(argv[2]),c=atoi(argv[3]),d=atoi(argv[4]);
 Graph G; G.make(a,b,c,d);
 R scale=argc>5?stold(argv[5]):0,slack=argc>6?stold(argv[6]):0;
 R bd=G.solve(true,scale,slack),db=G.solve(false,scale,slack);
 cerr<<setprecision(10)<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<G.a.size()<<" "<<bd<<" "<<db<<"\n";
}
