#include <cmath>
#include <algorithm>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <ctime>
using namespace std;
using U=uint64_t;
U seed;
inline unsigned rnd(){ seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; return seed>>32;}
inline int pick(int n){return (U(rnd())*n)>>32;}
int g[50][7],deg[50],col[50],s[50],cnt[50][6],freq[384],cost,bad;
void edge(int a,int b){g[a][deg[a]++]=b;g[b][deg[b]++]=a;}
void init(){
  for(int i=0;i<25;i++){
    edge(i,i/5*5+(i+1)%5);edge(i+25,25+i/5*5+(i+2)%5);
    for(int m=0;m<5;m++)edge(i,25+m*5+(i%5+25-m*(i/5))%5);
  }
}
void reset(){
  cost=bad=0;memset(freq,0,sizeof freq);memset(cnt,0,sizeof cnt);
  for(int& c:col)c=pick(6);
  for(int i=0;i<50;i++){
    int t=64*col[i];
    for(int j:g[i]){cnt[i][col[j]]++; t|=1<<col[j];}
    s[i]=t;cost+=freq[t]++;bad+=cnt[i][col[i]];
  }
  bad/=2;
}
inline void change(int v,int b){
  int a=col[v];col[v]=b;
  bad+=cnt[v][b]-cnt[v][a];
  cost-=--freq[s[v]];s[v]+=(b-a)*64;cost+=freq[s[v]]++;
  for(int w:g[v]){
    int d=((!cnt[w][b]++)<<b)-((!--cnt[w][a])<<a);
    cost-=--freq[s[w]];s[w]+=d;cost+=freq[s[w]]++;
  }
}
void report(int r,int st){
  printf("restart %d step %d t %.2f cost %d bad %d\n",r,st,clock()/1e6,cost,bad);
  for(int c:col)printf("%d",c);puts("");fflush(stdout);
  if(!cost&&!bad)exit(0);
}
int main(int argc,char** argv){
  seed=atoi(argv[1]);int ns=atoi(argv[2]);double T=atof(argv[3]),end=atof(argv[4]);int wt=atoi(argv[5]);int bias=atoi(argv[6]);
  init(); int best=10; U hist[11]={};
  for(int r=1;;r++){
    reset();int low=10;
    for(int st=0;st<ns;st+=100){
      double t=T*pow(end/T,1.*st/ns);U p[26];for(int i=1;i<=25;i++)p[i]=4294967296.*exp(-i/t);
      for(int z=0;z<100;z++){
        int v=pick(50);
        if(bias&&pick(100)<bias){
          for(int it=0;it<18 && freq[s[v]]==1 && !cnt[v][col[v]];it++)v=pick(50);
          int j=pick(9);if(j<7)v=g[v][j];
        }
        int a=col[v],b=pick(5);b+=(b>=a);
        if((!bad || !cnt[v][a]) && cnt[v][b] && wt>=10)continue;
        int old=cost+wt*bad;
        change(v,b);
        int d=cost+wt*bad-old;
        if(d>0 && (d>25 || rnd()>=p[d])){change(v,a);continue;}
        if(!bad&&cost<low){
          low=cost;if(low<best){best=low;report(r,st);}
        }
      }
    }
    hist[low]++;
    if(r%5000==0){printf("%d %.2fs mins:",r,clock()/1e6);for(auto i:hist)printf(" %lu",i);puts("");fflush(stdout);}
  }
}
