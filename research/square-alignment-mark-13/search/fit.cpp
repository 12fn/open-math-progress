// Optional numerical discovery. None of these calculations are trusted.
// Six representative 13 by 3 strips, each replicated by all eight symmetries.
// For each monomial orbit, distribute its required coefficient between strips.
#include <bits/stdc++.h>
using namespace std;
using V=vector<double>;
constexpr int N=169,n=13;
int perm[8][N+1];
using Term=pair<int,int>;
struct Rect {
 int h,w,a,b,r;
 vector<int> cell;
 vector<int> m;
 vector<Term> t;
 int start;
};
int canon(int i,int j){
 int d=INT_MAX;
 for(auto& g:perm){
   int a=g[i],b=g[j];if(a>b)swap(a,b);
   d=min(d,a*170+b);
 }
 return d;
}
vector<Rect> rect;
map<int,vector<int>> terms;
int dim;
V base;
double offset;
map<pair<int,int>,double> weight;
void proj(V& x){
 for(auto& [k,t]:terms){
  double s=0;for(int i:t)s+=x[i];s/=t.size();for(int i:t)x[i]-=s;
 }
}
void had(double *p,int d){
 for(int h=1;h<d;h*=2)for(int i=0;i<d;i+=h*2){
  for(int j=i;j<i+h;j++){
   double a=p[j],b=p[j+h];p[j]=a+b;p[j+h]=a-b;
  }
 }
}
double dot(const V& x,const V& y){return inner_product(x.begin(),x.end(),y.begin(),0.);}
void axpy(V& x,double d,const V& y){for(int i=0;i<dim;i++)x[i]+=y[i]*d;}
double raw;
using II=pair<int,int>;
vector<vector<vector<II>>> mapmask;
void init(){
 const int w=3,rad=4,longdist=12;
 for(int i=0;i<8;i++){
  for(int j=0;j<N;j++){
    int a=j/n,b=j%n;if(i&1)a=12-a;if(i&2)b=12-b;if(i&4)swap(a,b);
    perm[i][j]=a*n+b;
  }
  perm[i][N]=N;
 }
 for(int b=0;b<=(13-w)/2;b++){
  Rect z={13,w,0,b,w*13};
  for(int i=0;i<13;i++)for(int j=0;j<w;j++)z.cell.push_back(i*13+b+j);
  z.start=dim;
  for(int j=0;j<z.r;j++)for(int i=j;i>=max(0,j-longdist);i--){
   int u=z.cell[i],v=z.cell[j];
   int a=abs(u/n-v/n),c=abs(u%n-v%n);
   if(a+c>rad)continue;

   if(i==j)u=N;
   z.t.emplace_back(u,v);
   z.m.push_back((1<<0)|((i==j)?0:1<<(j-i)));
   terms[canon(u,v)].push_back(dim++);
  }
  rect.push_back(z);
 }
 base.resize(dim);
 map<int,double> req;offset=0;
 for(int i=0;i<N;i++){
    offset+=.5;req[canon(i,N)]+=.5;
    for(int j=0;j<i;j++){
       int a=abs(i/n-j/n),b=abs(i%n-j%n);if(a<b)swap(a,b);
       double f=weight[{a,b}]*.25;
       offset-=f;
       req[canon(i,j)]-=f;req[canon(i,N)]-=f;req[canon(j,N)]-=f;
    }
 }
 for(auto [k,f]:req)if(abs(f)>1e-12){
   assert(terms[k].size());
   for(int p:terms[k])base[p]=f/terms[k].size();
 }
 for(auto& z:rect){
  if(z.h!=13)continue;
  vector<vector<II>> m(z.r);
  for(int k=0;k<z.t.size();k++){
    auto [u,v]=z.t[k];
    int j=(v/n)*z.w+v%n-z.b;
    m[j].emplace_back(z.m[k]>>1,z.start+k);
  }
  mapmask.push_back(m);
 }
}
// Smooth the maximum of the two children and save the derivative.
double fastsoft(double z,double tau,double& p){
 if(z>tau*32){p=0;return z;}
 if(z< -tau*32){p=1;return 0;}
 double a=exp(z/tau);
 p=1/(1+a);
 return tau*log(1+a);
}
double buf[2][1<<12],ph[39][1<<12],loc[1<<12];
int maxbit(int i){return i?32-__builtin_clz(i):0;}
// Reverse scan for the optimum, forward scan for the gradient.
template<bool sm>
double dp(const Rect& z,int k,const V& x,V&g,double tau){
 vector<int> bits(z.r+1);
 auto& ma=mapmask[k];
 for(int i=z.r-1;i>=0;i--){
  bits[i]=max(0,bits[i+1]-1);
  for(auto [m,p]:ma[i])bits[i]=max(bits[i],maxbit(m));
  assert(bits[i]<=12);
 }
 buf[z.r%2][0]=0;
 for(int i=z.r-1;i>=0;i--){
   auto *cur=buf[i%2],*next=buf[1-i%2];
   int d=1<<bits[i],mask=(1<<bits[i+1])-1;
   fill_n(loc,d,0.);
   for(auto [m,p]:ma[i])loc[m]=x[p]+base[p];
   had(loc,d);
   for(int j=0;j<d;j++){
      double a=next[(j*2)&mask]+loc[j];
      double b=next[(j*2+1)&mask]-loc[j];
      if(sm)cur[j]=a+fastsoft(b-a,tau,ph[i][j]);
      else cur[j]=max(a,b);
   }
 }
 double val=buf[0][0];
 if(!sm)return val;
 buf[0][0]=1;
 for(int i=0;i<z.r;i++){
  auto *cur=buf[i%2],*next=buf[1-i%2];
  int d=1<<bits[i],mask=(1<<bits[i+1])-1;
  fill_n(next,mask+1,0.);
  for(int j=0;j<d;j++){
    double a=cur[j]*ph[i][j],b=cur[j]-a;
    next[(j*2)&mask]+=a;next[(j*2+1)&mask]+=b;
    loc[j]=a-b;
  }
  had(loc,d);
  for(auto [m,p]:ma[i])g[p]=loc[m];
 }
 return val;
}
double eval2(const V& x,V&g,double tau){
 double f=offset;
 int k=0;
 for(auto& z:rect)f+=dp<true>(z,k++,x,g,tau);
 proj(g);return f;
}
double actual(V& x,V&g){
 double f=offset;int k=0;
 for(auto&z:rect)if(z.h==13)f+=dp<false>(z,k++,x,g,0);
 return f;
}
// L-BFGS on the affine space of redistributions.
void solve2(V& x,double tau,int nsteps){
 V g(dim),xx(dim),gg(dim);
 deque<V> s,y;deque<double> rho;
 double f=eval2(x,g,tau);
 for(int it=0;it<nsteps;it++){
  if(it%50==0)fprintf(stderr,"%g %d dims %d %.8f raw %.8f g %.6g\n",tau,it,dim,f,actual(x,g),sqrt(dot(g,g)));
  V p=g;
  int m=s.size();double alpha[64];
  for(int j=m-1;j>=0;j--){alpha[j]=rho[j]*dot(s[j],p);axpy(p,-alpha[j],y[j]);}
  double scale=m?1./(rho.back()*dot(y.back(),y.back())):tau;
  for(double &v:p)v*=scale;
  for(int j=0;j<m;j++)axpy(p,alpha[j]-rho[j]*dot(y[j],p),s[j]);
  double d=dot(g,p);if(d<1e-15)break;
  double step=1;
  for(;;step*=.5){
    xx=x;axpy(xx,-step,p);
    double v=eval2(xx,gg,tau);
    if(v<=f-.001*step*d || step<1e-6){
     f=v;break;
    }
  }
  x.swap(xx);g.swap(gg);
  axpy(xx,-1,x);axpy(gg,-1,g);
  double r=dot(xx,gg);
  if(r>1e-20){
    if(m==20){s.pop_front();y.pop_front();rho.pop_front();}
    s.push_back(xx);y.push_back(gg);rho.push_back(1./r);
  }
 }
}
void save2(V &x,string path){
 ofstream o(path);o<<setprecision(16);
 for(auto&z:rect){
  o<<z.a<<" "<<z.b<<" "<<z.h<<" "<<z.w<<" "<<z.t.size();
  for(int i=0;i<z.t.size();i++)o<<" "<<z.t[i].first<<" "<<z.t[i].second<<" "<<(x[i+z.start]+base[i+z.start]);
  o<<endl;
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 int a,b;double f;
 while(cin>>a>>b>>f)weight[{a,b}]=f/(a==b||!b?2:4);
 init();
 V x(dim);
 for(double t=.01;t>1e-6;t*=.5)solve2(x,t,251);
 save2(x,argv[1]);
}
