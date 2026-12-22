// Referee's independent solver. Different prime (t=-31, modulus 31^12), different enumeration:
// every labelled biconnected support containing the mark 01, up to the marked symmetry group,
// with every ordinary multiplicity >=1. NO cut pruning, NO score L, NO edge-count cap, NO planarity.
#include <bits/stdc++.h>
using namespace std; using u=uint64_t; typedef long long ll;
const int P=31,K=12; u pw[K+1],M; int v;
u md(ll x){x%=(ll)M; return x<0?x+M:x;}
u mul(u a,u b){return (u)((unsigned __int128)a*b%M);}
u addm(u a,u b){u c=a+b; return c>=M?c-M:c;} u subm(u a,u b){return a>=b?a-b:a+M-b;}
int val(u x){int k=0; while(x%P==0){x/=P;k++;} return k;}
struct T{string n;u r;}; vector<T> tg; vector<pair<int,int>> E; unsigned long long nodes=0; ll fam=0;
int mult[40]; unsigned S0; vector<int> eid;
void rec(const vector<u>&a,const vector<int>&ids,int n,int piv,const vector<int>&live){
  nodes++; int r=ids.size(),len=a.size(),pm=K;
  for(int j=1;j<len;j++) if(a[j]){int c=n*__builtin_popcount(j)+__builtin_popcount(j&((1<<piv)-1)); if(c<pm)pm=min(pm,c+val(a[j]));}
  vector<int> l2; for(int x:live){u d=subm(a[0],tg[x].r); if(d%pw[pm]==0)l2.push_back(x);}
  if(l2.empty())return;
  if(pm==K){ if(r)fam++; for(int x:l2){printf("S %s %u %d",tg[x].n.c_str(),S0,r); for(int e:eid)printf(" %d",mult[e]); for(int z:ids)printf(" F%d",z); puts("");} return;}
  if(piv==r){rec(a,ids,n+1,0,l2);return;}
  int e=ids[piv]; vector<int> nx; for(int i=0;i<r;i++)if(i!=piv)nx.push_back(ids[i]);
  {vector<u> b(len/2); int st=1<<piv; for(int j=0;j<len;j+=2*st)for(int h=0;h<st;h++){u hi=n>=K?0:(a[j+h+st]%pw[K-n])*pw[n]; b[j/2+h]=addm(a[j+h],hi);} rec(b,nx,n,piv,l2);}
  mult[e]++; rec(a,ids,n,piv+1,l2); mult[e]--;
}
int comps(int S,bool&tog,int skip=-1,bool mark=false){ // S over all pairs index in E
  int c[12];for(int i=0;i<v;i++)c[i]=i; function<int(int)> f=[&](int x){while(c[x]!=x)x=c[x];return x;};
  for(int i=0;i<(int)E.size();i++)if(S>>i&1){auto[x,y]=E[i];if(x!=skip&&y!=skip)c[f(x)]=f(y);}
  if(mark&&skip!=0&&skip!=1)c[f(0)]=f(1);
  int k=0;for(int i=0;i<v;i++)if(i!=skip&&f(i)==i)k++; tog=f(0)==f(1); return k;}
int main(int c,char**av){ v=atoi(av[1]); pw[0]=1;for(int i=1;i<=K;i++)pw[i]=pw[i-1]*P; M=pw[K];
  for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)if(j>1)E.push_back({i,j});
  u t=md(-P),o=md(1-P); auto pr=[&](u x,int k){u r=1;while(k--)r=mul(r,x);return r;};
  ifstream f(av[2]); string line; while(getline(f,line)){istringstream s(line);int n,m;string k;s>>n>>k>>m;if(n!=v)continue;
    vector<ll> q;ll x;while(s>>x)q.push_back(x); u y=0;for(int i=q.size()-1;i>=0;i--)y=addm(mul(y,t),md(q[i]));
    y=mul(y,mul(pr(t,v),pr(o,v-1))); if(q[0]==1)y=subm(0,y); tg.push_back({k+"/"+to_string(m),y});}
  int m=E.size(); vector<vector<int>> G; vector<int> p(v);iota(p.begin(),p.end(),0);
  map<pair<int,int>,int> ix;for(int i=0;i<m;i++)ix[E[i]]=ix[{E[i].second,E[i].first}]=i;
  vector<int> q(v-2);iota(q.begin(),q.end(),2); do{for(int s=0;s<2;s++){p[0]=s;p[1]=1-s;for(int i=2;i<v;i++)p[i]=q[i-2];vector<int> g(m);for(int i=0;i<m;i++)g[i]=ix[{p[E[i].first],p[E[i].second]}];G.push_back(g);}}while(next_permutation(q.begin(),q.end()));
  // f at t^v scale: a present ordinary set S with k components
  vector<u> F(1<<m); bool tog; for(int S=0;S<1<<m;S++){int k=comps(S,tog); F[S]=tog?subm(0,mul(pr(t,v+1-k),pr(o,2*k-2))):mul(pr(t,v-k),pr(o,2*k-3));}
  vector<int> all;for(int i=0;i<(int)tg.size();i++)all.push_back(i); int sup=0;
  for(int S=0;S<1<<m;S++){ bool ok=true; if(__builtin_popcount(S)>3*v-7)continue; for(auto&g:G){int R=0;for(int i=0;i<m;i++)if(S>>i&1)R|=1<<g[i];if(R<S){ok=false;break;}} if(!ok)continue;
    if(comps(S,tog)!=1)continue; for(int x=0;x<v&&ok;x++)if(comps(S,tog,x,true)!=1)ok=false; if(!ok)continue;
    sup++; eid.clear();for(int i=0;i<m;i++)if(S>>i&1)eid.push_back(i),mult[i]=1; S0=S; int s=eid.size();
    vector<u> a(1<<s); // index bit set = variable z present => start with values, absent set
    for(int A=0;A<1<<s;A++){int R=S;for(int i=0;i<s;i++)if(A>>i&1)R&=~(1<<eid[i]);a[A]=F[R];}
    for(int i=0;i<s;i++)for(int A=0;A<1<<s;A++)if(A>>i&1)a[A]=subm(a[A],a[A^(1<<i)]);
    for(int A=0;A<1<<s;A++){int k=__builtin_popcount(A);a[A]=k>=K?0:(a[A]%pw[K-k])*pw[k];}
    rec(a,eid,0,0,all);
  }
  fprintf(stderr,"v %d targets %zu supports %d nodes %llu families %lld\n",v,tg.size(),sup,nodes,fam);
}
