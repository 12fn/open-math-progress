// Simulated annealing of sets of base words. Search heuristic only.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
uint64_t state;
unsigned rnd(){state^=state<<13;state^=state>>7;state^=state<<17;return state>>16;}
int pick(unsigned n){return (uint64_t(rnd())*n)>>32;}
int v,s,g,w,t,A,B,m;
const int N=600;
int key[N][N],cnt[N*N],cost;
using Word=array<int,4>;
Word x[6000];
int rot(int i,int r){
 int a=i>=v?v:0;
 if(i>=a+(a?B:A)) return i;
 return i+( (i-a)%g+r>=g?r-g:r );
}
int group(int x){
 if(x<v)return x/2;
 int a=(s-v)/2;
 return x-v<4*a?(x-v)/4:(x-v)/2-a;
}
void setup(){
 int serial=0;
 for(int i=0;i<v+s;i++)for(int j=i;j<v+s;j++)if(!key[i][j]){
  int id=++serial;
  for(int r=0;r<g;r++){
   int a=rot(i,r),b=rot(j,r);
   if(key[a][b] || group(a)==group(b) || ((a<v?a>=A:a>=v+B)&&(b<v?b>=A:b>=v+B)))cnt[id]=1;
   key[a][b]=key[b][a]=id;
  }
 }
}
inline void drop(int a,int b){cost-=--cnt[key[a][b]]>0;}
inline void put(int a,int b){cost+=cnt[key[a][b]]++>0;}
inline void setat(int i,int k,int b){
 int a=x[i][k];
 for(int l=0;l<4;l++)if(l!=k){
   drop(a,x[i][l]); put(b,x[i][l]);
 }
 x[i][k]=b;
}
int main(int argc,char**argv){
 // v s period fixedV fixedS seed steps trials
 v=atoi(argv[1]);s=atoi(argv[2]);g=atoi(argv[3]);w=atoi(argv[4]);t=atoi(argv[5]);state=atoi(argv[6])+1;
 A=v-w;B=s-t;
 int steps=atoi(argv[7]),trials=atoi(argv[8]);
 setup();
 vector<int> slots;
 for(int j=0;j<B/g;j++)for(int d=0;d<(v-1)/2;d++) slots.push_back(v+j*g);
 if(!w&&!t&&g==1&&slots.size()%2)slots.pop_back();
 for(int i=v+B;i<v+s;i++)for(int d=0;d<A/(2*g);d++)slots.push_back(i);
 m=slots.size()/2;
 if(m*2!=int(slots.size()))return 2;
 int best=1<<30;
 for(int z=0;z<trials;z++){
  shuffle(slots.begin(),slots.end(),mt19937(rnd()));
  for(int i=0;i<m;i++){
   x[i]={pick(v),pick(v),rot(slots[i*2],pick(g)),rot(slots[i*2+1],pick(g))};
   for(int k=1;k<4;k++)for(int l=0;l<k;l++)put(x[i][k],x[i][l]);
  }
  double prob=1;
  for(int h=0;h<steps&&cost;h++){
   if(!(h%1024))prob=exp(-2.7*exp(1.4*h/steps));
   int i=pick(m),k=pick(4);
   if(pick(10)){
    int loops=min(2*m,2+3*m/(1+cost));
    while(loops--){
     int l=pick(3);if(l>=k)l++;
     if(cnt[key[x[i][k]][x[i][l]]]>1)break;
     i=pick(m);k=pick(4);
    }
   }
   int a=x[i][k],j=pick(m),l=(k&2)+pick(2),b=x[j][l],old=cost;
   int typ=pick(10);
   if(k<2 && typ<5){
    b=pick(v);j=-1;
   }else if(g>1 && typ<(k<2?7:4)){
    b=rot(a,pick(g));j=-1;
   }else if(j==i)continue;
   if(b==a)continue;
   setat(i,k,b);
   if(j!=-1)setat(j,l,a);
   if(cost>old&&(rnd()+0.5)/4294967296.0>(cost==old+1?prob:pow(prob,cost-old))){
    setat(i,k,a);if(j!=-1)setat(j,l,b);
   }
   best=min(best,cost);
   if(!cost){
    fprintf(stderr,"%d %d %d %d %d win %d %d\n",v,s,g,w,t,z,h);
    for(int u=0;u<m;u++)printf("%d %d %d %d\n",x[u][0],x[u][1],x[u][2]-v,x[u][3]-v);
    return 0;
   }
  }
  for(int i=0;i<m;i++)for(int k=1;k<4;k++)for(int l=0;l<k;l++)drop(x[i][k],x[i][l]);
 }
 fprintf(stderr,"%d %d %d %d %d best %d\n",v,s,g,w,t,best);
 return 1;
}
