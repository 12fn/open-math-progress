// stdin: one clause per line "P1 ; P2 ; .. | Q1 ; Q2" (agents space separated). For every family of legal cycles on the union digraph of the premises
// with all premises legal and all conclusions banned, search two markets that break RI-worst, from the definition. Prints OK/BAD per line.
#include "core.hpp"
int main(){ vector<string> in; string s; while(getline(cin,s))in.push_back(s); vector<int> res(in.size()); long fam=0; 
#pragma omp parallel for schedule(dynamic,1) reduction(+:fam) num_threads(4)
 for(size_t t=0;t<in.size();t++){ vector<V> P,Q; bool q=0; V c; stringstream ss(in[t]); string w; int n=0;
  auto fl=[&]{if(c.size())(q?Q:P).push_back(rot(c));c.clear();};
  while(ss>>w){ if(w==";")fl(); else if(w=="|"){fl();q=1;} else {c.push_back(stoi(w));n=max(n,c.back()+1);} } fl();
  Prof G(n); for(auto&p:P)for(size_t k=0;k<p.size();k++){int a=p[k],b=p[(k+1)%p.size()]; if(!count(G[a].begin(),G[a].end(),b))G[a].push_back(b);}
  auto cy=cycles(G); for(auto&x:cy)x=rot(x); vector<V> fr; bool ok=1; for(auto&x:Q)if(count(P.begin(),P.end(),x)){ok=1;goto done;}
  for(auto&x:cy)if(!count(P.begin(),P.end(),x)&&!count(Q.begin(),Q.end(),x))fr.push_back(x);
  if(fr.size()>20){ok=0;}
  for(long m=0;ok&&m<(1L<<fr.size());m++){ auto L=P; for(size_t k=0;k<fr.size();k++)if(m>>k&1)L.push_back(fr[k]); Prof A,B;int i; fam++; if(!findfail(G,L,B,A,i))ok=0; }
  done: res[t]=ok; }
 long bad=0; for(size_t t=0;t<in.size();t++){ if(!res[t]){bad++;} puts(res[t]?"OK":"BAD"); } fprintf(stderr,"clauses %zu families %ld bad %ld\n",in.size(),fam,bad); }
