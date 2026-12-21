#include "defs.hpp"
mt19937 rng(1);
Graph sample(){
 int order[84];for(int i=0;i<84;i++)order[i]=i/3;
 while(true){
  Graph g{};
  int k=84;
  for(;k;k-=2){
   int i=order[k-1],t=(uint64_t(rng())*(k-1))>>32;
   int j=order[t];swap(order[t],order[k-2]);
   if(i==j||(g[i]&bit(j))||(g[i]&g[j])||(adj(g,g[i])&g[j]))break;
   g[i]|=bit(j);g[j]|=bit(i);
  }
  if(!k)return g;
 }
}
double a[28][28];
bool psd(const Graph &h){
 for(int i=0;i<28;i++)for(int j=0;j<=i;j++)a[i][j]=i==j?6:int(h[i]>>j&1);
 for(int j=0;j<28;j++){
  if(a[j][j]<1e-9)return false;
  for(int i=j+1;i<28;i++){
   double x=a[i][j]/a[j][j];
   for(int k=j+1;k<=i;k++)a[i][k]-=x*a[k][j];
  }
 }
 return true;
}
int pent(const Graph &g,const Graph &h){
 int n=0;
 for(int i=0;i<28;i++)each(j,g[i])if(j>U(i))each(k,g[j])if(k>U(i))
 each(l,g[k])if(l>U(i)&&l!=j)each(t,g[l]&g[i])if(t>j){
  n++;U s=bit(i)|bit(j)|bit(k)|bit(l)|bit(t);s|=adj(g,s);
  int w=0;each(v,s)w+=popcount(h[v]&s);if(w<36)return -1;
 }
 return n;
}
int main(int argc,char **argv){
 int cnt[30][2]={},n=atoi(argv[1]);if(argc>2)rng.seed(atoi(argv[2]));
 for(int i=0;i<n;i++){
  Graph g=sample(),h=H(g);
  int p=pent(g,h); bool f=psd(h);cnt[p+1][f]++;
  if(p>=0&&f)show(g);
 }
 for(int i=0;i<30;i++)if(cnt[i][0]+cnt[i][1])fprintf(stderr,"%d %d %d\n",i-1,cnt[i][0],cnt[i][1]);
 fprintf(stderr,"time %.3f\n",double(clock())/CLOCKS_PER_SEC);
}
