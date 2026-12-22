#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int n,m,k,r; vector<array<int,2>>E; vector<vector<int>>F; int last_[64]; vector<u> rec; long cnt=0,bad1=0,bad2=0; int st[128]; map<array<int,2>,int> id;
void leaf(){cnt++; u key=0; for(auto&f:F){int c=0,L=f.size(); for(int i=0;i<L;i++){int a=f[i],b=f[(i+1)%L]; auto it=id.find({a,b}); if(it!=id.end()) c+=st[it->second]; else c+=!st[id[{b,a}]];} if(c==0||c==L)bad1++; key=key*8+(c&7);} rec.push_back(key);}
void go(int i,const u*R,u in){ if(i==m){leaf();return;} int a=E[i][0],b=E[i][1];
 for(int d=0;d<2;d++){int x=d?a:b,y=d?b:a; if(y==r) continue; if(R[y]>>x&1) continue; u in2=in|1ull<<y; bool ok=true; for(int v:{a,b}) if(last_[v]==i&&v!=r&&!(in2>>v&1)) ok=false; if(!ok)continue;
  u Q[64]; for(int v=0;v<n;v++) Q[v]=(R[v]>>x&1)?R[v]|R[y]:R[v]; st[i]=d; go(i+1,Q,in2);} }
int main(){cin>>n>>m>>k>>r; E.resize(m); for(int i=0;i<m;i++){cin>>E[i][0]>>E[i][1]; id[{E[i][0],E[i][1]}]=i; last_[E[i][0]]=last_[E[i][1]]=i;} F.resize(k); for(auto&f:F){int L;cin>>L;f.resize(L);for(int&x:f)cin>>x;}
 u R[64]; for(int v=0;v<n;v++)R[v]=1ull<<v; go(0,R,0); sort(rec.begin(),rec.end()); long d=unique(rec.begin(),rec.end())-rec.begin(); cout<<cnt<<" "<<d<<" "<<bad1<<" "<<bad2<<"\n";}
