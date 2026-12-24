// Small Presburger decision library: canonical minimal DFAs over 5 binary tracks,
// MOST significant bit first, leading zeros allowed. Substitution is done on the linear forms, never on machines.
#pragma once
#include <bits/stdc++.h>
using namespace std;
constexpr int NV=5, SY=1<<NV;
struct D{ vector<array<int,SY>> t; vector<char> acc; }; // start state 0, BFS-numbered, minimal => equal languages <=> equal D
extern vector<D> pool; extern unordered_map<string,int> pidx; extern size_t biggest;
inline int intern(D&d){ // minimise (Moore), canonical BFS renumber
  int n=d.t.size(); biggest=max(biggest,(size_t)n); vector<int> cl(n); int nc=1; {bool a=0,b=0; for(char x:d.acc)(x?a:b)=1; nc=a+b; for(int i=0;i<n;i++)cl[i]=nc==2?d.acc[i]:0;}
  while(true){ unordered_map<string,int> m; m.reserve(2*n); vector<int> nl(n); string s; s.resize((SY+1)*4);
    for(int i=0;i<n;i++){int*p=(int*)&s[0];p[0]=cl[i];for(int z=0;z<SY;z++)p[z+1]=cl[d.t[i][z]]; nl[i]=m.emplace(s,(int)m.size()).first->second;}
    int k=m.size(); cl.swap(nl); if(k==nc)break; nc=k; }
  vector<int> rep(nc,-1),num(nc,-1),order; for(int i=0;i<n;i++)if(rep[cl[i]]<0)rep[cl[i]]=i;
  num[cl[0]]=0;order.push_back(cl[0]); D r;
  for(size_t i=0;i<order.size();i++){int s=rep[order[i]];array<int,SY>row;for(int z=0;z<SY;z++){int c=cl[d.t[s][z]];if(num[c]<0){num[c]=order.size();order.push_back(c);}row[z]=num[c];}r.t.push_back(row);r.acc.push_back(d.acc[s]);}
  string key((char*)r.t.data(),r.t.size()*sizeof(r.t[0])); key.append(r.acc.data(),r.acc.size());
  auto it=pidx.find(key); if(it!=pidx.end())return it->second; int id=pool.size(); pool.push_back(move(r)); pidx.emplace(move(key),id); return id; }
inline int constD(bool b){ static int c[2]={-1,-1}; if(c[b]<0){D d;array<int,SY>a;a.fill(0);d.t.push_back(a);d.acc.push_back(b);c[b]=intern(d);}return c[b]; }
extern map<array<int,3>,int> opc;
inline int notD(int a){ array<int,3>k{2,a,0};auto it=opc.find(k);if(it!=opc.end())return it->second; D d=pool[a];for(auto&x:d.acc)x=!x;int r=intern(d);opc[k]=r;return r;}
inline int andD(int a,int b){ if(a>b)swap(a,b); if(a==b)return a; int F=constD(0),T=constD(1); if(a==F||b==F)return F; if(a==T)return b; if(b==T)return a;
  array<int,3>k{0,a,b};auto it=opc.find(k);if(it!=opc.end())return it->second;
  // copies: pool may be reallocated in intern
  const D&A=pool[a];const D&Bb=pool[b]; auto dead=[](const D&d){for(size_t i=0;i<d.t.size();i++)if(!d.acc[i]){bool s=1;for(int z=0;z<SY;z++)if(d.t[i][z]!=(int)i){s=0;break;}if(s)return(int)i;}return -1;};
  int da=dead(A),db=dead(Bb); unordered_map<long long,int> m; vector<pair<int,int>> q; D r; 
  auto get=[&](int x,int y){ if(x==da||y==db){x=-1;y=-1;} long long key=((long long)(x+1)<<32)|(unsigned)(y+1); auto e=m.emplace(key,(int)q.size()); if(e.second)q.push_back({x,y}); return e.first->second;};
  get(0,0); for(size_t i=0;i<q.size();i++){auto[x,y]=q[i];array<int,SY>row; if(x<0){row.fill(i);r.acc.push_back(0);}else{for(int z=0;z<SY;z++)row[z]=get(A.t[x][z],Bb.t[y][z]);r.acc.push_back(A.acc[x]&&Bb.acc[y]);}r.t.push_back(row);}
  int id=intern(r); opc[k]=id; return id; }
struct B{int id; static B constant(bool b){return{constD(b)};} B operator&(B o)const{return{andD(id,o.id)};} B operator!()const{return{notD(id)};} B operator|(B o)const{return !((!*this)&(!o));} bool empty()const{return id==constD(0);} };
struct N{array<int,NV>u; long c; N(){u.fill(0);c=0;} explicit N(long v){u.fill(0);c=v;} static N var(int i){N x;x.u[i]=1;return x;}
 N operator+(N o)const{N r=*this;for(int i=0;i<NV;i++)r.u[i]+=o.u[i];r.c+=o.c;return r;} N operator-(N o)const{N r=*this;for(int i=0;i<NV;i++)r.u[i]-=o.u[i];r.c-=o.c;return r;}};
// form f = u.x + c <= 0.  value v of prefix; next 2v+u.z; saturate when the verdict is decided for every continuation INCLUDING the empty one
inline B leq0(N f){ static map<pair<array<int,NV>,long>,int> memo; auto mk=make_pair(f.u,f.c);auto it=memo.find(mk);if(it!=memo.end())return{it->second};
  long P=0,M=0;for(int x:f.u)x>0?P+=x:M-=x; long bnd=-f.c; const long HI=LONG_MAX,LO=LONG_MIN;
  auto norm=[&](long v){ if(v>=M&&v>bnd)return HI; if(v<=-P&&v<=bnd)return LO; return v;};
  map<long,int> id; vector<long> q; D d; auto get=[&](long v){v=norm(v);auto e=id.emplace(v,(int)q.size());if(e.second)q.push_back(v);return e.first->second;};
  get(0); for(size_t i=0;i<q.size();i++){long v=q[i];array<int,SY>row;for(int z=0;z<SY;z++){ if(v==HI||v==LO){row[z]=i;continue;} long w=2*v;for(int j=0;j<NV;j++)if(z>>j&1)w+=f.u[j];row[z]=get(w);}d.t.push_back(row);d.acc.push_back(v==LO||(v!=HI&&v<=bnd));}
  int r=intern(d);memo[mk]=r;return{r};}
inline B le(N a,N b){return leq0(a-b);} inline B lt(N a,N b){N f=a-b;f.c+=1;return leq0(f);} inline B eq(N a,N b){return le(a,b)&le(b,a);}
inline B ev(N a){ // last symbol decides parity; empty word = all zeros
  D d; for(int s=0;s<2;s++){array<int,SY>row;for(int z=0;z<SY;z++){int p=0;for(int j=0;j<NV;j++)if(z>>j&1)p^=a.u[j]&1;row[z]=p;}d.t.push_back(row);d.acc.push_back(((s+a.c)&1)==0);} return{intern(d)};}
inline bool run(int id,const long*x){int s=0;for(int b=40;b>=0;b--){int z=0;for(int j=0;j<NV;j++)z|=((x[j]>>b)&1)<<j;s=pool[id].t[s][z];}return pool[id].acc[s];}
// some accepted word (shortest)
inline bool witness(int id,long*x){const D&d=pool[id];vector<int>p(d.t.size(),-2),sy(d.t.size());vector<int>q{0};p[0]=-1;for(size_t i=0;i<q.size();i++){int s=q[i];if(d.acc[s]){vector<int>w;for(int c=s;p[c]!=-1;c=p[c])w.push_back(sy[c]);for(int j=0;j<NV;j++)x[j]=0;for(int a=w.size()-1;a>=0;a--)for(int j=0;j<NV;j++)x[j]=2*x[j]+(w[a]>>j&1);return true;}for(int z=0;z<SY;z++){int t=d.t[s][z];if(p[t]==-2){p[t]=s;sy[t]=z;q.push_back(t);}}}return false;}
