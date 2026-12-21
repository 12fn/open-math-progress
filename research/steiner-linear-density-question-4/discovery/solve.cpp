// Numerical search only.  Run the independent integer checker on exported data.
#include <bits/stdc++.h>
using namespace std;
using vec=vector<double>;
int m,k,n;
struct Tri{int a,b,c; double s,d;};
vector<Tri> tr;
int id(int i,int j){if(i>j)swap(i,j);return j*(j+1)/2+i;}
double dot(const vec&x,const vec&y){return inner_product(x.begin(),x.end(),y.begin(),0.);}
void axpy(vec&x,double a,const vec&y){for(int i=0;i<n;i++)x[i]+=a*y[i];}
struct Hist{vec s,y;double rho,al;};
int main(int argc,char**argv){
 m=atoi(argv[1]); k=atoi(argv[2]); double eps=argc>3?atof(argv[3]):1e-5;
 int N=argc>4?atoi(argv[4]):3000; double ratio=argc>5?atof(argv[5]):1.;
 n=m*(m+1)/2;vec b(n),x(n),g(n),z(n),s(n),d(n);
 for(int j=0;j<m;j++)for(int i=0;i<=j;i++){
    b[id(i,j)]=(i==j?1.:2.)*(i%k<m%k?ratio:1.)*(j%k<m%k?ratio:1.);
    for(int l=max(j,i+k);l<m;l++)tr.push_back({id(i,j),id(i,l),id(j,l),0.,0.});
 }
 for(auto&t:tr){b[t.a]-=eps;b[t.b]-=eps;b[t.c]-=eps;}
 deque<Hist> h; double scale=1./m;
 for(int iter=0;iter<=N;iter++){
  z=g;g=b;for(auto&v:g)v=-v;
  double f=-dot(b,x), worst=0;
  for(auto&t:tr){t.s=x[t.a]+x[t.b]+x[t.c];double y=max(0.,t.s);worst=max(worst,y);f+=0.5*y*y;g[t.a]+=y;g[t.b]+=y;g[t.c]+=y;}
  double err=0;for(auto v:g)err=max(err,abs(v));
  double dual=dot(b,x)-accumulate(b.begin(),b.end(),0.)*worst/3.;
  if(iter==N||err<1e-12||dual>1e-9||iter%500==0){
    cerr<<m<<" "<<k<<" "<<ratio<<" "<<iter<<" "<<f<<" "<<err<<" "<<dual<<" "<<worst<<"\n";
    if(err<1e-12||dual>1e-9||iter==N){
      if(argc>6){ofstream out(argv[6]);out<<setprecision(17);for(double v:x)out<<v<<"\n";}
      return 0;
    }
  }
  if(iter){
    axpy(z,-1.,g);for(auto&v:z)v=-v;
    double a=dot(z,s);
    if(a>0){
      scale=a/dot(z,z);
      if(h.size()>=20)h.pop_front();
      h.push_back({s,z,1./a,0.});
    }
  }
  d=g;for(auto it=h.rbegin();it!=h.rend();++it){
    it->al=dot(it->s,d)*it->rho;axpy(d,-it->al,it->y);
  }
  for(auto&v:d)v*=scale;
  for(auto&u:h)axpy(d,u.al-u.rho*dot(u.y,d),u.s);
  for(auto&v:d)v=-v;
  double bd=dot(b,d),la=1.;
  for(auto&t:tr)t.d=d[t.a]+d[t.b]+d[t.c];
  double lo=0,hi=1e25;
  for(int it=0;it<24;it++){
    double a=-bd,c=0.;
    for(auto&t:tr)if(t.s+la*t.d>0){a+=t.d*t.s;c+=t.d*t.d;}
    if(a+c*la>0)hi=la;else lo=la;
    double lp=c?-a/c:1e25;
    if(abs(la-lp)<1e-9*la)break;
    la=lp<=lo||lp>=hi?min(2*la,(lo+hi)/2):lp;
  }
  s=d;for(auto&v:s)v*=la;axpy(x,1.,s);
 }
}
