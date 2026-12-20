// Search only. Infeasible-start predictor-corrector LP, slack form of cuts.
#include<bits/stdc++.h>
using namespace std;
using V=vector<double>;
using I=vector<int>;
const int E=325, R=25, M=975, H=E*R;
int u[E],v[E];
vector<I>A;
V b,c,x,y,z;
int m,n;
double dot(const V&a,const V&b){return inner_product(a.begin(),a.end(),b.begin(),0.);}
double norm(const V&a){return sqrt(dot(a,a));}
void dump(string pre);
struct Factor {
 vector<V>L;
 Factor(V&d):L(m,V(m)){
   for(int i=0;i<n;i++)for(int a:A[i])for(int j:A[i])L[a][j]+=d[i];
   double reg=1.e-9+1.e-13*(*max_element(d.begin(),d.end())); for(int i=0;i<m;i++)L[i][i]+=reg;
   for(int i=0;i<m;i++){
     double *li=L[i].data();
     double r=1./sqrt(max(1e-12,li[i]));li[i]=r;
     for(int j=i+1;j<m;j++)li[j]*=r;
     for(int k=i+1;k<m;k++)if(li[k]){
       double a=li[k]; double* dst=L[k].data();
       for(int j=k;j<m;j++)dst[j]-=a*li[j];
     }
   }
 }
 void solve(V&w){
   for(int i=0;i<m;i++){
     w[i]*=L[i][i];double a=w[i];
     for(int j=i+1;j<m;j++)w[j]-=a*L[i][j];
   }
   for(int i=m-1;i>=0;i--){
     double s=0;
     for(int j=i+1;j<m;j++)s+=w[j]*L[i][j];
     w[i]=(w[i]-s)*L[i][i];
   }
 }
};
double alpha(V&t,V&dt,double step=1.){
 double a=1;
 for(int i=0;i<n;i++)if(dt[i]<0)a=min(a,-step*t[i]/dt[i]);
 return a;
}
void opt(string pre){
 m=b.size();n=c.size();
 x.assign(n,0.04);z=c;y.assign(m,0.);
 for(int i=0;i<n;i++)z[i]+=30;
 for(int i=0;i<E;i++)y[i]=-30;
 for(int i=H;i<n;i++)x[i]=1;
 for(int it=0;it<90;it++){
   V p=b,q=c,d(n),dx(n),dy(m),dz(n);
   for(int i=0;i<n;i++){
     for(int j:A[i])p[j]-=x[i],q[i]-=y[j];
     q[i]-=z[i]; d[i]=x[i]/z[i];
   }
   double mu=dot(x,z)/n,pr=dot(c,x),du=dot(b,y);
   cerr<<it<<" "<<setprecision(11)<<pr<<" "<<du<<" "<<mu<<" "<<norm(p)<<" "<<norm(q)<<endl;
   if(!isfinite(mu))return;
   if(mu<1e-4)dump(pre);
   if(mu<2e-7)break;
   Factor f(d);
   auto step=[&](double tgt,bool correct){
     dy=p;
     for(int i=0;i<n;i++){
       dx[i]=(tgt-(correct?dx[i]*dz[i]:0))/z[i]-x[i]-d[i]*q[i];
       for(int j:A[i])dy[j]-=dx[i];
     }
     f.solve(dy);
     for(int i=0;i<n;i++){
       double s=0;for(int j:A[i])s+=dy[j];
       dz[i]=q[i]-s;dx[i]+=d[i]*s;
     }
   };
   step(0,false);double a=alpha(x,dx),h=alpha(z,dz);
   double mu1=0;
   for(int i=0;i<n;i++)mu1+=(x[i]+a*dx[i])*(z[i]+h*dz[i]);
   step(mu*pow(min(1.,mu1/(n*mu)),3),true);
   a=alpha(x,dx,.995);h=alpha(z,dz,.995);
   for(int i=0;i<n;i++)x[i]+=a*dx[i],z[i]+=h*dz[i];
   for(int j=0;j<m;j++)y[j]+=h*dy[j];
 }
}
vector<I> cuts;
void dump(string pre){
 ofstream o(pre+".dual"),w(pre+".frac");
 w<<setprecision(13);
 for(int i=0;i<H;i++)w<<x[i]<<" "<<z[i]<<"\n";
 const long long S=100000;
 vector<long long> t;
 for(double a:y)t.push_back(llround(S*a));
 for(int i=M;i<m;i++)t[i]=min(t[i],0LL);
 for(int e=0;e<E;e++){
   t[e]=10000*S;
   for(int i=e*R;i<(e+1)*R;i++){
     long long val=llround(c[i]*S);
     for(int j:A[i])if(j!=e)val-=t[j];
     t[e]=min(t[e],val);
   }
 }
 long long s=0;
 for(int j=0;j<m;j++)s+=t[j]*llround(b[j]);
 o<<S<<" "<<s<<"\n";
 for(int j=0;j<M;j++)o<<t[j]<<(j==E-1||(j>=E&&(j-E+1)%26==0)?"\n":" ");
 for(int j=M;j<m;j++)if(t[j]){
   o<<-t[j];for(int a:cuts[j-M])o<<" "<<a;
   o<<"\n";
 }
}
void add(I sub){
 vector<int> mask(M);
 for(int i:sub)mask[i]=1;
 for(int i=0;i<H;i++)if(mask[A[i][0]]+mask[A[i][1]]+mask[A[i][2]]>=2)A[i].push_back(b.size());
 A.push_back({(int)b.size()}); b.push_back(sub.size()/2); c.push_back(0);
 cuts.push_back(sub);
}
int main(int argc,char**argv){
 ifstream in("search/input"); b.assign(M,1);
 for(int e=0;e<E;e++){
   int q;in>>u[e]>>v[e]>>q;
   for(int r=0;r<R;r++){
     in>>q;c.push_back(q);
     A.push_back({e,E+r*26+u[e],E+r*26+v[e]});
   }
 }
 if(argc>2){
  ifstream f(argv[2]);string line;
  while(getline(f,line)){
   istringstream a(line);I s;int j;
   while(a>>j)s.push_back(j);
   if(s.size())add(s);
  }
 }
 opt(argv[1]);
}
