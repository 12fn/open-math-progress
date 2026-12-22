// Independent referee code: rooted binary trees, rooted/unrooted MAST, brute-force checks.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> VI; typedef mt19937_64 Rng;
struct Tree{ VI l,r,lab; int root=-1;            // lab>=0 for leaves
  int leaf(int x){l.push_back(-1);r.push_back(-1);lab.push_back(x);return root=l.size()-1;}
  int join(int a,int b){l.push_back(a);r.push_back(b);lab.push_back(-1);return root=l.size()-1;}
  int size()const{return l.size();}
  int add(const Tree&t){int o=size();for(int i=0;i<t.size();i++){l.push_back(t.l[i]<0?-1:t.l[i]+o);r.push_back(t.r[i]<0?-1:t.r[i]+o);lab.push_back(t.lab[i]);}return root=t.root+o;}
};
inline VI post(const Tree&t,int v=-1){ VI o,s{v<0?t.root:v}; while(s.size()){int x=s.back();s.pop_back();o.push_back(x);if(t.l[x]>=0){s.push_back(t.l[x]);s.push_back(t.r[x]);}} reverse(o.begin(),o.end());return o;}
inline VI leaves(const Tree&t,int v=-1){VI o;for(int x:post(t,v))if(t.l[x]<0)o.push_back(t.lab[x]);return o;}
inline Tree sub(const Tree&t,int v){Tree u;VI m(t.size(),-1);for(int x:post(t,v))m[x]=t.l[x]<0?u.leaf(t.lab[x]):u.join(m[t.l[x]],m[t.r[x]]);return u;}
// restriction to labels with keep[lab]; root=-1 if empty
inline Tree restrict_(const Tree&t,const vector<char>&k){Tree u;VI m(t.size(),-1);for(int x:post(t)){ if(t.l[x]<0){if(k[t.lab[x]])m[x]=u.leaf(t.lab[x]);}
  else{int a=m[t.l[x]],b=m[t.r[x]];m[x]=a<0?b:b<0?a:u.join(a,b);}} u.root=m[t.root];return u;}
inline string canon(const Tree&t,int v){ if(t.l[v]<0)return to_string(t.lab[v]);string a=canon(t,t.l[v]),b=canon(t,t.r[v]);if(b<a)swap(a,b);return "("+a+","+b+")";}
// unrooted canonical form: reroot at smallest label by explicit graph search
struct Graph{ vector<VI> g; VI lab; };
inline Graph unroot(const Tree&t){ Graph G;int n=t.size();G.g.assign(n,{});G.lab=t.lab; for(int x:post(t))if(t.l[x]>=0){ if(x==t.root){int a=t.l[x],b=t.r[x];G.g[a].push_back(b);G.g[b].push_back(a);} else for(int c:{t.l[x],t.r[x]}){G.g[x].push_back(c);G.g[c].push_back(x);} } return G;}
inline string ucanon(const Tree&t){ Graph G=unroot(t);VI L=leaves(t);if(L.size()==1)return to_string(L[0]);int m=*min_element(L.begin(),L.end()),s=-1;for(int x:post(t))if(t.lab[x]==m)s=x;
  function<string(int,int)> f=[&](int v,int p)->string{ if(G.lab[v]>=0)return to_string(G.lab[v]);vector<string>c;for(int w:G.g[v])if(w!=p)c.push_back(f(w,v));sort(c.begin(),c.end());string o="(";for(auto&z:c)o+=z+",";return o+")";};
  return to_string(m)+"|"+f(G.g[s][0],s);}
// ---- DP. "Clades" = generic binary DAG in topological order. Repeated labels allowed (multi-label transversal use).
struct Clades{ VI a,b,lab; vector<pair<int,int>> cuts; }; // cuts: pairs (side, opposite side)
inline Clades rootedC(const Tree&t){Clades c;VI m(t.size());for(int x:post(t)){m[x]=c.a.size();if(t.l[x]<0){c.a.push_back(-1);c.b.push_back(-1);c.lab.push_back(t.lab[x]);}else{c.a.push_back(m[t.l[x]]);c.b.push_back(m[t.r[x]]);c.lab.push_back(-1);}}return c;}
inline Clades edgeC(const Tree&t){Clades c;Graph G=unroot(t);map<pair<int,int>,int> id;
  // iterative directed edge evaluation (v away from p)
  auto get=[&](int v0,int p0){vector<pair<int,int>> st{{v0,p0}};while(st.size()){auto e=st.back();if(id.count(e)){st.pop_back();continue;}int v=e.first,p=e.second;
     if(G.lab[v]>=0){id[e]=c.a.size();c.a.push_back(-1);c.b.push_back(-1);c.lab.push_back(G.lab[v]);st.pop_back();continue;}
     int k[2],j=0;bool ok=true;for(int w:G.g[v])if(w!=p){auto it=id.find({w,v});if(it==id.end()){ok=false;st.push_back({w,v});}else if(j<2)k[j++]=it->second;}
     if(ok){assert(j==2);id[e]=c.a.size();c.a.push_back(k[0]);c.b.push_back(k[1]);c.lab.push_back(-1);st.pop_back();}} return id[{v0,p0}];};
  for(int v=0;v<(int)G.g.size();v++)for(int w:G.g[v])get(w,v);
  for(auto&e:id)c.cuts.push_back({e.second,id[{e.first.second,e.first.first}]});return c;}
struct Table{int n,m;vector<uint16_t> d;uint16_t&at(int i,int j){return d[(size_t)i*m+j];}};
inline Table dp(const Clades&S,const Clades&T){Table q{(int)S.a.size(),(int)T.a.size(),{}};q.d.assign((size_t)q.n*q.m,0);
 for(int i=0;i<q.n;i++){uint16_t*R=&q.at(i,0);if(S.a[i]<0){for(int j=0;j<q.m;j++)R[j]=T.a[j]<0?(T.lab[j]==S.lab[i]):max(R[T.a[j]],R[T.b[j]]);continue;}
  uint16_t*A=&q.at(S.a[i],0),*B=&q.at(S.b[i],0);for(int j=0;j<q.m;j++){int v=max(A[j],B[j]);if(T.a[j]>=0){int x=T.a[j],y=T.b[j];v=max({v,(int)R[x],(int)R[y],A[x]+B[y],A[y]+B[x]});}R[j]=v;}}return q;}
inline int Rmast(const Tree&S,const Tree&T){Table q=dp(rootedC(S),rootedC(T));return q.at(q.n-1,q.m-1);}
inline int Amast(const Tree&S,const Tree&T){ if(S.size()==1||T.size()==1)return Rmast(S,T); Clades a=edgeC(S),b=edgeC(T);Table q=dp(a,b);int z=0;for(auto&e:a.cuts)for(auto&f:b.cuts)z=max(z,q.at(e.first,f.first)+q.at(e.second,f.second));return z;}
inline void trace(const Clades&S,const Clades&T,Table&q,int i,int j,VI&o){int v=q.at(i,j);if(!v)return;if(S.a[i]<0){o.push_back(S.lab[i]);return;}int a=S.a[i],b=S.b[i];
 if(q.at(a,j)==v)return trace(S,T,q,a,j,o);if(q.at(b,j)==v)return trace(S,T,q,b,j,o);int x=T.a[j],y=T.b[j];assert(x>=0);
 if(q.at(i,x)==v)return trace(S,T,q,i,x,o);if(q.at(i,y)==v)return trace(S,T,q,i,y,o);
 if(q.at(a,x)+q.at(b,y)==v){trace(S,T,q,a,x,o);trace(S,T,q,b,y,o);}else{assert(q.at(a,y)+q.at(b,x)==v);trace(S,T,q,a,y,o);trace(S,T,q,b,x,o);}}
inline VI Rset(const Tree&S,const Tree&T){Clades a=rootedC(S),b=rootedC(T);Table q=dp(a,b);VI o;trace(a,b,q,q.n-1,q.m-1,o);return o;}
// ---- generators
inline Tree randSplit(VI L,Rng&g,int mode){ // 0 yule/coalescent-like uniform split, 1 very unbalanced, 2 balanced, 3 mixture
  Tree t;function<int(int,int)> f=[&](int a,int b)->int{int n=b-a;if(n==1)return t.leaf(L[a]);int k;int md=mode==3?g()%3:mode; if(md==0)k=1+g()%(n-1);else if(md==1)k=min<int>(n-1,1+g()%3);else k=n/2;int x=f(a,a+k),y=f(a+k,b);return t.join(x,y);};
  f(0,L.size());return t;}
inline Tree uniformTree(VI L,Rng&g){ // uniform rooted: random leaf insertion
  int n=L.size();VI l{-1},r{-1},p{-1},lb{L[0]};int root=0;for(int i=1;i<n;i++){int e=g()%l.size();int x=l.size();l.push_back(-1);r.push_back(-1);p.push_back(-1);lb.push_back(L[i]);int y=x+1;l.push_back(e);r.push_back(x);p.push_back(p[e]);lb.push_back(-1);if(p[e]<0)root=y;else(l[p[e]]==e?l[p[e]]:r[p[e]])=y;p[e]=p[x]=y;}
  Tree t;t.l=l;t.r=r;t.lab=lb;t.root=root;return t;}
inline VI iota_(int n){VI v(n);iota(v.begin(),v.end(),0);return v;}
inline VI shuf(int n,Rng&g){VI v=iota_(n);shuffle(v.begin(),v.end(),g);return v;}
inline Tree comb(const VI&L){Tree t;int c=t.leaf(L.back());for(int i=(int)L.size()-2;i>=0;i--){int x=t.leaf(L[i]);c=t.join(x,c);}return t;} // L[0] peeled first
inline Tree balanced(const VI&L){Rng g(1);return randSplit(L,g,2);}
// random SPR (rooted) or leaf swap
inline Tree mutate_(const Tree&t0,Rng&g){Tree t=t0;int n=t.size();if(g()%2){VI L;for(int i=0;i<n;i++)if(t.l[i]<0)L.push_back(i);int a=L[g()%L.size()],b=L[g()%L.size()];swap(t.lab[a],t.lab[b]);return t;}
  VI p(n,-1);for(int i=0;i<n;i++)if(t.l[i]>=0)p[t.l[i]]=p[t.r[i]]=i;for(int tr=0;tr<50;tr++){int x=g()%n;if(x==t.root)continue;int q=p[x],s=t.l[q]==x?t.r[q]:t.l[q];VI in(n,0);for(int y:post(t,x))in[y]=1;int e=g()%n;if(in[e]||e==q||e==s)continue;
   if(p[q]<0){t.root=s;p[s]=-1;}else{(t.l[p[q]]==q?t.l[p[q]]:t.r[p[q]])=s;p[s]=p[q];}
   int pe=p[e];t.l[q]=x;t.r[q]=e;if(pe<0)t.root=q;else(t.l[pe]==e?t.l[pe]:t.r[pe])=q;return t;}return t;}
