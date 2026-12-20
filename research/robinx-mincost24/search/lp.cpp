// Standalone primal-dual predictor-corrector LP. Cuts count internal edges
// of odd sets of rows. A column counts once when it hits two or three.
#include "game.h"
constexpr int M=1800,K=V+M,T=H-N;
alignas(64) double L[M][M],b[M],price[K],x[K],z[K],y[M],dx[K],dy[M],dz[K],ds[K],rc[K],rp[M],d[K],rhs[M],q[K];
vector<int> col[K];
int m=T,n=V;
vector<vector<int>> cuts;
double dot(double *a,double *b,int l){
 double s=0;
 for(int i=0;i<l;i++)s+=a[i]*b[i];
 return s;
}
void factor(){
 for(int i=0;i<m;i++)fill(L[i],L[i]+i+1,0.);
 for(int j=0;j<n;j++)
  for(int a:col[j])for(int h:col[j])if(h<=a)L[a][h]+=d[j];
 for(int i=0;i<m;i++){
  L[i][i]+=1e-8;
  for(int j=0;j<i;j++)
   L[i][j]=(L[i][j]-dot(L[i],L[j],j))*L[j][j];
  double v=L[i][i]-dot(L[i],L[i],i);
  v=max(v, 1e-9);
  L[i][i]=1/sqrt(v);
 }
}
void solve(){
 for(int i=0;i<m;i++)dy[i]=(rhs[i]-dot(L[i],dy,i))*L[i][i];
 for(int i=m-1;i>=0;i--){
  double a=dy[i]*=L[i][i];
  for(int j=0;j<i;j++)dy[j]-=L[i][j]*a;
 }
}
double step(double *v,double *dir){
 double a=1;
 for(int j=0;j<n;j++)if(dir[j]<0)a=min(a,-v[j]/dir[j]);
 return a;
}
void direction(double sigma){
 copy(rp,rp+m,rhs);
 for(int j=0;j<n;j++){
  q[j]=-x[j]-d[j]*rc[j];
  if(sigma>=0)q[j]+=(sigma-dx[j]*dz[j])/z[j];
  for(int h:col[j])rhs[h]-=q[j];
 }
 solve();
 for(int j=0;j<n;j++){
  double s=0;for(int i:col[j])s+=dy[i];
  dx[j]=q[j]+d[j]*s;dz[j]=rc[j]-s;
 }
}
void lp(){
 fill(x,x+n,1./R);fill(z,z+n,200.);fill(y,y+m,0.);
 for(int it=0;it<90;it++){
  copy(b,b+m,rp);
  for(int j=0;j<n;j++){
   d[j]=x[j]/z[j];rc[j]=price[j]-z[j];
   for(int i:col[j])rp[i]-=x[j],rc[j]-=y[i];
  }
  double mu=dot(x,z,n)/n;
  cerr<<it<<" "<<dot(x,price,n)<<" "<<dot(y,b,m)<<" "<<mu*n<<" "<<*max_element(d,d+n)<<endl;
  if(mu*n<0.0003){cerr<<m<<" "<<it<<" "<<setprecision(11)<<dot(x,price,n)<<" "<<dot(y,b,m)<<" "<<mu*n<<endl;return;}
  factor();direction(-1);
  double a=step(x,dx),h=step(z,dz),mu1=0;
  for(int j=0;j<n;j++)mu1+=(x[j]+a*dx[j])*(z[j]+h*dz[j]);
  direction(mu*pow(mu1/(n*mu),3));
  a=min(1.,.997*step(x,dx));h=min(1.,.997*step(z,dz));
  for(int j=0;j<n;j++)x[j]+=a*dx[j],z[j]+=h*dz[j];
  for(int i=0;i<m;i++)y[i]+=h*dy[i];
 }
 exit(3);
}
void addcut(vector<int> S){
 bool f[H]={};for(int i:S)f[i]=true;
 for(int v=0;v<V;v++){
  int a=0;for(int i:inc[v])a+=f[i];
  if(a>=2)col[v].push_back(m);
 }
 b[m]=int(S.size()/2);col[n++].push_back(m++);
 cuts.push_back(S);
}
void save(string name){
 ofstream out(name+".dual");
 const long long scale=1000000;
 out<<scale<<" "<<cuts.size()<<endl;
 long long p[M]={};
 for(int i=E;i<T;i++)p[i]=llround(y[i]*scale);
 for(int i=T;i<m;i++)p[i]=min(0LL,llround(y[i]*scale));
 long long bound=0;
 for(int e=0;e<E;e++){
  long long best=1LL<<50;
  for(int v=e;v<V;v+=E){
   long long r=c[v]*scale;for(int h:col[v])if(h>=E)r-=p[h];
   best=min(best,r);
  }
  p[e]=best;
 }
 for(int h=0;h<m;h++)bound+=p[h]*int(b[h]);
 cerr<<"bound "<<bound<<" / "<<scale<<endl;
 for(int i=0;i<H;i++)out<<(i<T?p[i]:0)<<"\n";
 for(int i=T;i<m;i++){
  out<<p[i];for(int u:cuts[i-T])out<<" "<<u;out<<endl;
 }
 ofstream f(name+".data");f<<setprecision(10);
 for(int v=0;v<V;v++)f<<x[v]<<" "<<z[v]<<"\n";
}
// Greedily coarsen each round's fractional support graph and detect odd sets.
vector<vector<int>> separate(){
 vector<vector<int>> ret;
 for(int r=0;r<R;r++){
  double w[N][N]={};vector<int> a[N];
  for(int i=0;i<N;i++)a[i]={i};
  for(int e=0;e<E;e++)w[A[e]][B[e]]=w[B[e]][A[e]]=x[r*E+e];
  while(true){
   int u=-1,v=-1;double best=1e-5;
   for(int i=0;i<N;i++)if(a[i].size())for(int j=0;j<i;j++)if(a[j].size()&&w[i][j]>best)best=w[i][j],u=i,v=j;
   if(u<0)break;
   a[u].insert(a[u].end(),a[v].begin(),a[v].end());a[v].clear();
   double crossing=0;
   for(int i=0;i<N;i++)if(i!=u&&a[i].size())crossing+=(w[i][u]=w[u][i]+=w[i][v]);
   if(a[u].size()%2&&crossing<.9999){
    vector<int> s;for(int i:a[u])s.push_back(E+r*N+i);ret.push_back(s);
   }
  }
 }
 return ret;
}
int main(int argc,char **argv){
 input();fill(b,b+m,1.);
 for(int j=0;j<V;j++){
  price[j]=c[j];for(int i:inc[j])if(i<m)col[j].push_back(i);
 }
 for(int it=0;it<=atoi(argv[1]);it++){
  lp();save(argv[2]);
  auto Q=separate();if(!Q.size())break;
  for(auto &a:Q)addcut(a);
 }
}
