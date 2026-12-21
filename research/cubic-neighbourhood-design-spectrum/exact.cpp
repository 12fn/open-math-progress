#include "lower.hpp"
struct Item{int slack; int i;};
struct State{
 Item live[capacity];int n;


} st[43];
long long nodes[44],work[44],sols;
int best[43];

U weight(int s,int dep){U t=min(s,1<<18)>>10;return (dep<5?300:1400)+t*t;}
U gone[256];
bool dfs(int dep,U *cost,const Step *last=nullptr){
 nodes[dep]++;
 if(dep==42){sols++;return true;}
 State &s=st[dep],&f=st[dep+1];
 U few=~U(0);int p=-1;
 for(int i=0;i<252;i++)few=min(few,cost[i]|gone[i]);
 if(few==0)return false;
 for(int i=0;i<252;i++)if((cost[i]|gone[i])==few){p=i;break;}
 if(dep)last->update(dep-1);
 work[dep]+=s.n;
 U e1=edge[p];
 for(int z=0;z<s.n;z++){
  int id=s.live[z].i;const auto& x=rows[id];if((x.mask&e1)!=e1)continue;
  best[dep]=id;
  Step v;if(!v.build(dep,id))continue;


  for(int e:x.e)gone[e]=~U(0);
  int count=0;
  for(int u=0;u<s.n;u++){
   Item it=s.live[u];auto& y=rows[it.i];
   U mask=y.mask&x.mask;
   I c=y.sum(v.z);
   it.slack-=(c*c-4*P)>>22;
   f.live[count]=it;
   count+=!((U(it.slack)>>31)|(mask&(mask-1)));
  }
  f.n=count;
  if(count<41-dep){for(int e:x.e)gone[e]=0;continue;}
  alignas(64) U child[256];fill(child,child+252,0);
  for(int u=0;u<count;u++){
   Item it=f.live[u];auto& y=rows[it.i];
   U w=weight(it.slack,dep+1);for(int e:y.e)child[e]+=w;
  }
  if(dfs(dep+1,child,&v))return true;
  for(int e:x.e)gone[e]=0;
 }
 return false;
}
bool testp(Graph g){U cost[256];
 init(g);State& s=st[0];
 fill(cost,cost+252,0);s.n=m;
 for(int j=0;j<m;j++){
  int slack=(initial[j]+(1<<22)-1)>>22;U w=weight(slack,0);
  for(int e:rows[j].e)cost[e]+=w;
  s.live[j]={slack,j};
 }
 return dfs(0,cost);
}
#include "driver.hpp"
