// Numerical search only.  Run the independent integer checker on exported data.
#include <bits/stdc++.h>
using namespace std;
using vec=vector<double>;
int m,k,n;
struct Tri{int a,b,c,j;};
vector<Tri> tr;
int id(int i,int j){if(i>j)swap(i,j);return j*(j+1)/2+i;}
double dot(const vec&x,const vec&y){return inner_product(x.begin(),x.end(),y.begin(),0.);}
void axpy(vec&x,double a,const vec&y){for(int i=0;i<n;i++)x[i]+=a*y[i];}
struct Hist{vec s,y;double rho,al;};
int main(int argc,char**argv){
 m=atoi(argv[1]); k=atoi(argv[2]); double eps=argc>3?atof(argv[3]):1e-5;
 int N=argc>4?atoi(argv[4]):3000; double ratio=argc>5?atof(argv[5]):1.;
 bool upper=ratio<=0;ratio=ratio?abs(ratio):1;
 int d0=m*m;
 n=d0*(upper?1:3);vec b(n,upper?3.:1.),x(n),g(n),z(n),s(n),d(n);
 for(int i=0;i<n;i++)b[i]*=(i/m%m%k<m%k?ratio:1.)*(i%m%k<m%k?ratio:1.);
 for(int i=0;i<m;i++)for(int j=0;j<m;j++){
    auto ins=[&](int l,int u){if(u<=l)return;
      int a=m*i+j,b0=(upper?0:d0)+m*i+l,c0=(upper?0:2*d0)+m*j+l;
      tr.push_back({a,b0,c0,u-l});b[a]-=(u-l)*eps;for(int t=0;t<u-l;t++){b[b0+t]-=eps;b[c0+t]-=eps;}
    };
    if(j>=i+k||j<i-k)ins(0,m);
    else {ins(0,max(i,j)-k);ins(min(i,j)+k,m);}
 }
 deque<Hist> h; double scale=1./m;
 for(int iter=0;iter<=N;iter++){
  z=g;g=b;for(auto&v:g)v=-v;
  double f=-dot(b,x), worst=0;
  for(auto&t:tr){
     double A=x[t.a],sum=0,mx=0,sq=0;
     double *B=x.data()+t.b,*C=x.data()+t.c,*Y=g.data()+t.b,*Z=g.data()+t.c;
     for(int i=0;i<t.j;i++){
         double y=max(0.,A+B[i]+C[i]);mx=max(mx,y);sq+=y*y;sum+=y;Y[i]+=y;Z[i]+=y;
     }
     f+=sq*0.5;worst=max(worst,mx);g[t.a]+=sum;
  }
  double err=0;for(auto v:g)err=max(err,abs(v));
  double dual=dot(b,x)-accumulate(b.begin(),b.end(),0.)*worst/3.;
  if(iter==N||err<3e-13||dual>1e-9||iter%500==0){
    cerr<<m<<" "<<k<<" "<<ratio<<" "<<iter<<" "<<f<<" "<<err<<" "<<dual<<" "<<worst<<"\n";
    if(err<3e-13||dual>1e-9||iter==N){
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

  double lo=0,hi=1e25;
  for(int it=0;it<24;it++){
    double a=-bd,c=0.;
    for(auto&t:tr){
       double A=x[t.a],D=d[t.a];
       double *B=x.data()+t.b,*C=x.data()+t.c,*Y=d.data()+t.b,*Z=d.data()+t.c;
       for(int i=0;i<t.j;i++){
          double x0=A+B[i]+C[i],d0=D+Y[i]+Z[i],r=x0+la*d0>0?d0:0.;
          a+=r*x0;c+=r*r;
       }
    }
    if(a+c*la>0)hi=la;else lo=la;
    double lp=c?-a/c:1e25;
    if(abs(la-lp)<1e-9*la)break;
    la=lp<=lo||lp>=hi?min(2*la,(lo+hi)/2):lp;
  }
  s=d;for(auto&v:s)v*=la;axpy(x,1.,s);
 }
}
