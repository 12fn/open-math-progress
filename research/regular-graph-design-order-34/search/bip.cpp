#define main lifted_main
#include "lift.cpp"
#undef main
bool pricing;
int indexB[28][28];
int R[2000][6],m;
double a[2000],w[2000],y[252];
void prepare(){
 int k=0;
 m=0;
 for(int i=0;i<28;i++)for(int j=0;j<i;j++){
  indexB[i][j]=-1;
  if(adj[i][j])continue;
  bool ok=true;
  for(int z:nb[i])if(adj[z][j])ok=false;
  if(!ok)continue;
  indexB[i][j]=k++;
  for(int b=0;b<j;b++)if(indexB[i][b]>=0&&indexB[j][b]>=0)
  for(int c=0;c<b;c++)if(indexB[i][c]>=0&&indexB[j][c]>=0&&indexB[b][c]>=0){
   int ids[]={indexB[i][j],indexB[i][b],indexB[i][c],indexB[j][b],indexB[j][c],indexB[b][c]};
   memcpy(R[m++],ids,sizeof ids);
  }
 }
 assert(k==252&&m<=2000);
}
bool dual(int limitB){
 for(int i=0;i<m;i++)a[i]=w[i]=42./m;
 for(int t=0;t<limitB;t++){
  fill(y,y+252,1.);
  for(int i=0;i<m;i++)for(int e:R[i])y[e]-=a[i];
  double top=-1e10,mu=t/(t+3.);
  for(int i=0;i<m;i++){
   double z=0;for(int e:R[i])z+=y[e];
   top=max(top,z);
   double u=max(0.,a[i]+z/255.);
   a[i]=u+mu*(u-w[i]);
   w[i]=u;
  }
  if(42*top+0.00001<accumulate(y,y+252,0.)){
   for(int scale=10;scale<=100000000;scale*=10){
   int v[252];for(int i=0;i<252;i++)v[i]=round(y[i]*scale);
   long long val=accumulate(v,v+252,0LL);
   bool good=true;
   for(int i=0;i<m;i++){
    long long u=0;for(int e:R[i])u+=v[e];if(val<=42*u)good=false;
   }
   if(good){
    if(pricing){
     cout<<252;
     for(int x:v)cout<<" "<<x;
     cout<<"\n";
    }
    return true;
   }
   }
  }
 }
 return false;
}
int main(int argc,char**argv){
 n=28;p=1;limit=LLONG_MAX;
 iota(permu,permu+n,0);
 pricing=atoi(argv[3])==2;
 int id=0,u,hard=0;
 while(cin>>u){
  init();
  for(int j=0;j<14;j++){
   if(j)cin>>u;
   for(int k=0;k<14;k++)if(u>>k&1)edge(j,14+k);
  }
  id++;
  if(id%atoi(argv[1])!=atoi(argv[2]))continue;
  prepare();
  if(!dual(600)){
   if(pricing){cout<<0<<"\n";continue;}
   hard++;cout<<id<<" "<<m;
   if(atoi(argv[3])){
    if(solve())return 1;
    cout<<" "<<nodes;
   }
   cout<<endl;
  }
  if(id%500==0)cerr<<id<<" "<<hard<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 }
 cerr<<id<<" "<<hard<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
}
