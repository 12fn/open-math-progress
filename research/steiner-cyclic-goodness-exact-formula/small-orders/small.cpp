// Exact cover search for an STS(v) invariant under x -> x+step, natural cyclic order, no block inside k consecutive points.
// usage: small v k step seed seconds
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**a){int v=atoi(a[1]),k=atoi(a[2]),st=atoi(a[3]);mt19937 g(atoi(a[4]));double lim=atof(a[5]);
 vector<vector<int>> id(v,vector<int>(v,-1));int P=0;
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)if(id[i][j]<0){for(int s=0;s<v;s+=st){int x=(i+s)%v,y=(j+s)%v;id[x][y]=id[y][x]=P;}P++;}
 vector<int> sz(P,0);for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)sz[id[i][j]]++;
 struct R{vector<int>p;array<int,3>t;};vector<R> rows;set<array<int,3>> seen;
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)for(int l=j+1;l<v;l++){array<int,3>t{i,j,l};if(seen.count(t))continue;set<array<int,3>> orb;
  for(int s=0;s<v;s+=st){array<int,3>u{(i+s)%v,(j+s)%v,(l+s)%v};sort(u.begin(),u.end());orb.insert(u);seen.insert(u);}
  int q[3]={j-i,l-j,v-l+i};sort(q,q+3);if(q[0]+q[1]+1<=k)continue;
  map<int,int> cnt;for(auto&u:orb)for(int x=0;x<3;x++)for(int y=x+1;y<3;y++)cnt[id[u[x]][u[y]]]++;
  bool ok=true;R r;r.t=t;for(auto&e:cnt){if(e.second!=sz[e.first])ok=false;r.p.push_back(e.first);}if(ok)rows.push_back(r);}
 vector<vector<int>> by(P);for(int i=0;i<(int)rows.size();i++)for(int p:rows[i].p)by[p].push_back(i);
 vector<char> cov(P,0);vector<int> sol;long long nodes=0,cap=0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto fits=[&](int r){for(int p:rows[r].p)if(cov[p])return false;return true;};bool out=false;
 function<bool()> go=[&]()->bool{if(++nodes>cap){out=true;return false;}int b=-1,bn=1e9;for(int p=0;p<P;p++)if(!cov[p]){int n=0;for(int r:by[p])if(fits(r)&&++n>=bn)break;if(n<bn){bn=n;b=p;if(!n)return false;}}
  if(b<0)return true;vector<int> o;for(int r:by[b])if(fits(r))o.push_back(r);shuffle(o.begin(),o.end(),g);
  for(int r:o){for(int p:rows[r].p)cov[p]=1;sol.push_back(r);if(go())return true;sol.pop_back();for(int p:rows[r].p)cov[p]=0;if(out)return false;}return false;};
 for(cap=20000;el()<lim;cap=cap*5/4){nodes=0;out=false;sol.clear();fill(cov.begin(),cov.end(),0);
  if(go()){printf("FOUND %d %d %d :",v,k,st);for(int r:sol)printf(" %d,%d,%d",rows[r].t[0],rows[r].t[1],rows[r].t[2]);puts("");return 0;}
  if(!out){printf("NONE %d %d %d (exhausted)\n",v,k,st);return 0;}}
 printf("TIME %d %d %d\n",v,k,st);}
