// Cutting planes for a finite zero-sum game, approximating best responses by annealing.
#include<cstdio>
#include<cmath>
#include<algorithm>
#include<cstdlib>
#include<cstdint>
#include<vector>
#include<string>
#include<set>
#include<tuple>
using namespace std;
uint64_t seed=12345154;
uint32_t rng(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed>>16;}
int pick(int n){return uint64_t(rng())*n>>32;}
double unit(){return (rng()+.5)*0x1p-32;}
using V=vector<double>;
int n,N;
double W[400][400],D[400];int x[400];int len[400],idx[400][400],orb[400][400];
vector<string> grids;
vector<V> distances;
vector<int> mult;
int k,M;
V y;
set<V> seen;
double anneal(int steps){
  double t=.04,u=pow(.007,1./steps),f=0;
  for(int i=0;i<N;i++){x[i]=0;D[i]=1;}
  for(int p=0;p<steps;p++,t*=u){
   int i=pick(N),z=1-2*x[i];
   double d=z*D[i];
   if(d>=0||d>t*log(unit())){
    x[i]^=1;f+=d;
    for(int a=0;a<len[i];a++){
     int j=idx[i][a];D[j]-=z*W[i][j];
    }
   }
  }
  V h(M);
  int peak=0;
  string grid;
  for(int i=0;i<N;i++){
   grid+='0'+x[i];
   if(x[i]){
    peak++;
    for(int j=0;j<i;j++)if(x[j])h[orb[i][j]]++;
   }
  }
  for(int i=0;i<M;i++)h[i]=peak-h[i]/mult[i];
  if(seen.insert(h).second){distances.push_back(h);grids.push_back(grid);}
  return f;
}
double solve(V&weights,int k){
 int m=distances.size();
 vector<V> A(m+1,V(k+1,1.));
 for(int i=0;i<m;i++)for(int j=0;j<k;j++)A[i][j]=distances[i][j];
 vector<int> rows(m),cols(k);
 for(int i=0;i<k;i++)cols[i]=i;
 for(int i=0;i<m;i++)rows[i]=k+i;
 A[m][k]=0;
 while(true){
  int j=min_element(A[m].begin(),A[m].begin()+k)-A[m].begin();
  j=max_element(A[m].begin(),A[m].begin()+k)-A[m].begin();
  if(A[m][j]<1e-10)break;
  double rat=1e18;int i=-1;
  for(int a=0;a<m;a++)if(A[a][j]>1e-10&&A[a][k]/A[a][j]<rat){i=a;rat=A[a][k]/A[a][j];}
  if(i<0)exit(2);
  double z=A[i][j];A[i][j]=1;
  for(double &v:A[i])v/=z;
  for(int r=0;r<=m;r++)if(r!=i){
   double f=A[r][j];A[r][j]=0;
   for(int c=0;c<=k;c++)A[r][c]-=f*A[i][c];
  }
  swap(rows[i],cols[j]);
 }
 weights.assign(M,0);y.assign(m,0);
 for(int i=0;i<m;i++)if(rows[i]<k)weights[rows[i]]=A[i][k]/(-A[m][k]);
 for(int j=0;j<k;j++)if(cols[j]>=k)y[cols[j]-k]=A[m][j]/A[m][k];
 return -1/A[m][k];
}
int main(int argc,char**argv){
 n=atoi(argv[1]);N=n*n;int reps=atoi(argv[2]),steps=atoi(argv[3]),rounds=atoi(argv[4]);
 char c;int a,b;double v;
 int key[30][30];V weights;vector<pair<int,int>> axes;
 for(int r=1;r<=2*n;r++)for(int i=1;i<n;i++){
  int j=r-i;if(j<0||j>i)continue;
  key[i][j]=M++;mult.push_back(j&&j!=i?4:2);weights.push_back(0);axes.push_back({i,j});
  if(r<=7)k=M;
 }
 while(scanf(" %c%d%d%lf",&c,&a,&b,&v)==4){
  if(c=='B')break;
  if(c=='L'&&a+b<=7)weights[key[a][b]]=v;
 }
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){
  int r=abs(i/n-j/n),s=abs(i%n-j%n);if(r<s)swap(r,s);
  orb[i][j]=key[r][s];
 }
 for(int t=0;t<rounds;t++){
  for(int i=0;i<N;i++){
   len[i]=0;
   for(int j=0;j<N;j++)if(i!=j&&weights[orb[i][j]]>1e-11){
    int l=orb[i][j];W[i][j]=weights[l]/mult[l];idx[i][len[i]++]=j;
   }
  }
  double best=0;
  for(int i=0;i<reps;i++)best=max(best,anneal(steps));
  V z;
  double lo=solve(z,k);
  fprintf(stderr,"%d best %.7f low %.7f\n",t,best,lo);
  if(lo>= (n==13?58.00001:95.00001)){
    lo=solve(z,M);
    if(lo>=(n==13?58.00001:95.00001))break;
    k=M;
  }
  double mix=t<30?.17:t<90?.35:.75;
  for(int i=0;i<M;i++)weights[i]+=mix*(z[i]-weights[i]);
 }
 double lo=solve(weights,M);
 fprintf(stderr,"final %.8f\n",lo);
 for(int i=0;i<int(y.size());i++)if(y[i]>1e-9)printf("%lld %s\n",llround(y[i]*1e11),grids[i].c_str());
 for(int i=0;i<M;i++)if(weights[i]>1e-10)fprintf(stderr,"%d %d %.10f\n",axes[i].first,axes[i].second,weights[i]);
}
