// Untrusted finder for order 28. Includes solver and lift construction.
#define main random_main
#include "lift.cpp"
#undef main
int F,L,D,leftD;
int remd[20], Q[20][20], used;
using vec=vector<int>;
set<vec> visited;
ll lifts, hits;
int color(int x) {return x<L?x:(accumulate(Q[x],Q[x]+q,0)==2?L:L+1);}
vec canon(vec cols){
 for(;;){
  int prev=*max_element(cols.begin(),cols.end());
  vector<pair<array<int,4>,int>> seq;
  for(int i=0;i<q;i++){
   array<int,4> a={cols[i],-1,-1,-1};
   int u=0;
   for(int j=0;j<q;j++)for(int k=0;k<Q[i][j];k++)a[++u]=cols[j];
   sort(a.begin()+1,a.end());
   seq.push_back({a,i});
  }
  sort(seq.begin(),seq.end());
  int c=0;
  for(int j=0;j<q;j++){
   if(j&&seq[j].first!=seq[j-1].first)c++;
   cols[seq[j].second]=c;
  }
  if(c==q-1){
   vec a;
   for(auto &s:seq)a.push_back(color(s.second));
   for(auto &s:seq)for(auto &t:seq)a.push_back(Q[s.second][t.second]);
   return a;
  }
  if(c==prev){
   int f=1;
   while(seq[f].first!=seq[f-1].first)f++;
   vec best;
   for(int i=0;i<q;i++)if(cols[i]==cols[seq[f].second]){
    vec r=cols;r[i]=c+1;auto cand=canon(r);
    if(best.empty()||best>cand)best=cand;
   }
   return best;
  }
 }
}
vector<array<int,3>> E;
void undo(int a,int b){
 int x=a,y=b;
 do{
  d[x]--;d[y]--;adj[x][y]=adj[y][x]=0;
  x=permu[x];y=permu[y];
 }while(x!=a||y!=b);
}
void voltage(int step){
 if(step==(int)E.size()){
  lifts++;
  if(solve()){cerr<<"solution "<<p<<" "<<F<<" "<<L<<" "<<D<<endl;exit(0);}
  return;
 }
 auto [a,b,count]=E[step];
 for(int z=a==b;z<count;z++){
  int x=p*a,y=p*b+z;
  if(adj[x][y])continue;
  link_orbit(x,y);
  voltage(step+1);
  undo(x,y);
 }
}
void expand(){
 vec cols;
 for(int i=0;i<q;i++)cols.push_back(color(i));
 for(int i=L;i<q;i++)for(int j=L;j<i;j++)if(Q[i][j]&&cols[i]==L&&cols[j]==L)return;
 if(!visited.insert(canon(cols)).second)return;
 init();
 int x=q*p;
 if(p==2){
  if(F==L){for(int j=x;j<n;j+=2)edge(j,j+1);}
  else if(F==4){for(int i=x;i<x+3;i++)edge(i,n-1);}
  else if(F==6){
   for(int i=x;i<x+4;i++)edge(i,n-1-(i-x)/2);
   edge(n-1,n-2);
  }
  for(int i=L;i<q;i++)if(color(i)==L)edge(2*i,2*i+1);
 }
 for(int i=0;i<L;i++)link_orbit(i*p,x+i);
 E.clear();vec cmp(q);iota(cmp.begin(),cmp.end(),0);
 for(int i=0;i<q;i++)for(int j=0;j<=i;j++)
 for(int k=0;k<Q[i][j];k+=1+(i==j)){
  if(cmp[i]==cmp[j])E.push_back({i,j,p});
  else{
   int c=cmp[i];for(int &t:cmp)if(t==c)t=cmp[j];
   E.push_back({i,j,1});
  }
 }
 voltage(0);
}
void bfs(int u,int v){
 if(u==used){if(u==q)expand();return;}
 if(!remd[u]){bfs(u+1,u+1+(p!=7));return;}
 for(int j=v;j<=used&&j<q;j++){
  bool fresh=j==used;
  for(int t=0;t<=(fresh?1:0);t++){
   if(fresh){
    if(!t && !leftD)continue;
    if(t && used+leftD>=q)continue;
    remd[j]=2+t;
    if(!t)leftD--;
    used++;
   }
   if(remd[j]>(u==j) && (p!=2||!Q[u][j])){
    remd[u]--;remd[j]--;Q[u][j]++;Q[j][u]++;
    bfs(u,j+(p==2));
    remd[u]++;remd[j]++;Q[u][j]--;Q[j][u]--;
   }
   if(fresh){used--;if(!t)leftD++;}
  }
 }
}
int main(int argc,char **argv){
 n=28;p=atoi(argv[1]);F=atoi(argv[2]);L=atoi(argv[3]);D=atoi(argv[4]);q=(n-F)/p;
 limit=LLONG_MAX;
 for(int i=0;i<n;i++)permu[i]=i<q*p?i-i%p+(i+1)%p:i;
 used=max(L,1);leftD=D;
 if(L)for(int i=0;i<L;i++)remd[i]=2;
 else if(D){leftD--;remd[0]=2;}
 else remd[0]=3;
 bfs(0,p!=7);
 cout<<p<<" "<<F<<" "<<L<<" "<<D<<" "<<visited.size()<<" "<<lifts<<" "<<valid<<" "<<0<<endl;
}
