// Written by the referee: does a circular word d of length n over {-L,..,-1,1,..,L} (doubled, odd; or even letters if n odd) exist whose t-sums are a permutation of -(n-1),-(n-1)+2,...,n-1 ?
// Rotate so the window with sum n-1 starts at 0. No reversal, no position of the minimum assumed. Pure DFS with window bookkeeping + total-zero test + reachability of unseen extremes.
#include <bits/stdc++.h>
using namespace std; int n,t,L,d[200];bool seen[200];unsigned long long nd=0;long sol=0;int first=0;
bool go(int i,int tot,int win){ nd++;
  if(abs(tot)>L*(n-i))return false;
  if(i==n){ if(tot)return false; vector<int> f;bool ok=true;int w=win;for(int j=0;j<t-1&&ok;j++){w+=d[j]-d[n-t+j];int x=(w+n-1)/2;if(w<-(n-1)||w>n-1||seen[x])ok=false;else{seen[x]=1;f.push_back(x);}}for(int x:f)seen[x]=0;if(ok){sol++;for(int j=0;j<n;j++)printf("%d ",d[j]);puts("");}return ok;}
  if(i<t){ for(int v=-L;v<=L;v+=2){int s=win+v; if(s+L*(t-1-i)<n-1||s-L*(t-1-i)>n-1)continue; d[i]=v; if(i==t-1){if(s!=n-1)continue;seen[n-1]=1;} if(go(i+1,tot+v,s))return true; if(i==t-1)seen[n-1]=0;} return false;}
  for(int v=-L;v<=L;v+=2){int s=win+v-d[i-t]; if(s<-(n-1)||s>n-1)continue;int x=(s+n-1)/2;if(seen[x])continue; seen[x]=1;d[i]=v;bool r=go(i+1,tot+v,s);seen[x]=0;if(r)return true;}
  return false;}
int main(int c,char**v){n=atoi(v[1]);t=atoi(v[2]);L=atoi(v[3]);bool r=go(0,0,0);printf("n=%d t=%d doubled bound %d: %s nodes=%llu\n",n,t,L,r?"EXISTS":"NONE",nd);}
