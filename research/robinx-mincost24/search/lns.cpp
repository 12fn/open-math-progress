#include "game.h"
// MRV exact cover with pruning on independent prices
int w[V],conf[V],cnt[H],hist[H][24],hs[H],row[H],at[H],path[E],sol[E],used=0,m=0,lim,improved;
mt19937 rng;
long long nodes;
void linkrow(int i){row[m]=i;at[i]=m++;}
void hide(int i){
 int j=row[--m]; at[j]=at[i];row[at[i]]=j;
 for(int h=0;h<hs[i];h++){
  int v=hist[i][h];
  if(!conf[v]++)for(int u:inc[v])cnt[u]--;
 }
}
void show(int i){
 linkrow(i);
 for(int h=0;h<hs[i];h++){
  int v=hist[i][h];
  if(!--conf[v])for(int u:inc[v])cnt[u]++;
 }
}
int rem;
void rec(int depth,int t){
 if(m==0){
  if(t>0){for(int i=0;i<depth;i++)sol[path[i]%E]=path[i]/E;improved=t+rem;rem+=t;}
  return;
 }
 if(lim--<=0)return;
 int col=-1,mn=25,maxcost=-1,lb1=0,lb2=0;
 for(int x=0;x<m;x++){
  int i=row[x];if(!cnt[i])return;
  int h=0;while(conf[hist[i][h]])h++;
  int l=w[hist[i][h]];
  if(cnt[i]<mn||(cnt[i]==mn&&l>maxcost))col=i,mn=cnt[i],maxcost=l;
  (i<E?lb1:lb2)+=l;
 }
 if(lb1>=t||lb2>=2*t)return;
 int old=rem;
 for(int j=0;j<hs[col];j++){
  int v=hist[col][j];
  if(!conf[v]){
   if(w[v]>=t)break;
   for(int i:inc[v])hide(i);
   path[depth]=v;
   rec(depth+1,t-w[v]);
   for(int i:inc[v])show(i);
   t-=rem-old;old=rem;
   if(lim<=0||lb1>=t||lb2>=2*t)return;
  }
 }
}
void solve(vector<int>&rs,int cap){
 bool pick[R]={};for(int r:rs)pick[r]=1;
 m=0;int t=0;
 for(int r:rs)for(int i=0;i<N;i++)linkrow(E+r*N+i);
 for(int e=0;e<E;e++)if(pick[sol[e]])linkrow(e),t+=w[e+E*sol[e]];
 for(int x=0;x<m;x++)hs[row[x]]=0;
 for(int e=0;e<E;e++)if(pick[sol[e]])for(int r:rs){
  int v=r*E+e;
  for(int i:inc[v])hist[i][hs[i]++]=v;
 }
 for(int x=0;x<m;x++){
  int i=row[x];cnt[i]=hs[i];
  sort(hist[i],hist[i]+hs[i],[](int a,int b){return w[a]<w[b];});
 }
 lim=cap;rem=improved=0;
 rec(0,t);
 nodes+=cap-lim;
}
int main(int argc,char**argv){
 input();rng.seed(atoi(argv[1]));
 copy(init,init+E,sol);copy(c,c+V,w);
 int score=12494;
 for(int it=0;it<atoi(argv[2]);it++){
  vector<int> rs(R);iota(rs.begin(),rs.end(),0);
  shuffle(rs.begin(),rs.end(),rng);
  rs.resize(4+rng()%4);
  solve(rs,30000);
  if(improved){
   score-=improved;cerr<<it<<" "<<nodes<<" "<<score<<endl;emit(argv[3],sol);
  }
 }
 cerr<<"end "<<nodes<<endl;
}
