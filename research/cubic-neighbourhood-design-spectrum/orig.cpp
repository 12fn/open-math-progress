#include "defs.hpp"
double a[28][28];
bool inverse(const Graph& h){
 for(int i=0;i<28;i++)for(int j=0;j<28;j++)a[i][j]=i==j?6:int(h[i]>>j&1);
 for(int j=0;j<28;j++){
  if(a[j][j]<1e-9)return false;
  double x=1./a[j][j];a[j][j]=1.;
  for(int k=0;k<28;k++)a[j][k]*=x;
  for(int i=0;i<28;i++)if(i!=j){
   double y=a[i][j];a[i][j]=0.;
   for(int k=0;k<28;k++)a[i][k]-=y*a[j][k];
  }
 }
 return true;
}
int R[20000][6],m;
double b[20000],w[20000],y[252];
int dual(int lim){
 for(int i=0;i<m;i++)b[i]=w[i]=42./m;
 for(int t=0;t<lim;t++){
  fill(y,y+252,1.);
  for(int i=0;i<m;i++)for(int e:R[i])y[e]-=b[i];
  double top=-1e10,mu=t/(t+3.);
  for(int i=0;i<m;i++){
   double z=0;for(int e:R[i])z+=y[e];
   top=max(top,z);
   double u=max(0.,b[i]+z/150.);
   b[i]=u+mu*(u-w[i]);
   w[i]=u;
  }
  if(42*top+0.00001<accumulate(y,y+252,0.))return t+1;
 }
 return 0;
}
void test(Graph g,int lim){
 Graph h=H(g);if(!inverse(h))return;
 int ix[28][28],n=0,t=0;
 m=0; int count[252]={};
 for(int i=0;i<28;i++)each(j,h[i]&(bit(i)-1)){
  ix[i][j]=n++;
  U r=h[i]&h[j]&(bit(j)-1);
  each(k,r)each(l,r&h[k]&(bit(k)-1)){
   t++;
   double u=a[i][i]+a[j][j]+a[k][k]+a[l][l]+2*(a[i][j]+a[i][k]+a[i][l]+a[j][k]+a[j][l]+a[k][l]);
   if(u>1e20)continue;
   int edges[]={ix[i][j],ix[i][k],ix[i][l],ix[j][k],ix[j][l],ix[k][l]};
   for(int j=0;j<6;j++)count[R[m][j]=edges[j]]++;
   m++;
  }
 }
 int c=*min_element(count,count+252);
 printf("%d %d %d %d\n",t,m,c,c?dual(lim):-1);
}
int main(int argc,char**argv){
 Graph g;
 while(scanf("%u",&g[0])==1){for(int i=1;i<28;i++)assert(scanf("%u",&g[i])==1);test(g,atoi(argv[1]));}
 fprintf(stderr,"time %.3f\n",double(clock())/CLOCKS_PER_SEC);
}
