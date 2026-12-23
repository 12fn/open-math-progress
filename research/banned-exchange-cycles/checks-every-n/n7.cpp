// CNF for: a family of cycles on 7 agents obeys all relabelled witness clauses, every arc is usable, the family is not one of the 8
// exceptions, and the shortest legal cycle through 0->1 is 0,1,..,L-1. "check" replays an LRAT refutation against the same clause list,
// which it builds again from clauses7.txt. Usage: n7 build|check clauses7.txt L file
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <algorithm>
#include <unordered_map>
using namespace std; typedef vector<int> V; const int N=7;
int main(int ac,char**av){
  if(ac<5) return 2;
  vector<V> cy; map<V,int> ix;
  for(int m=1;m<(1<<N);m++){ V s; for(int i=0;i<N;i++) if(m>>i&1) s.push_back(i); if(s.size()<2) continue; do cy.push_back(s); while(next_permutation(s.begin()+1,s.end())); }
  sort(cy.begin(),cy.end(),[](const V&a,const V&b){return a.size()!=b.size()?a.size()<b.size():a<b;});
  for(size_t k=0;k<cy.size();k++) ix[cy[k]]=k+1;
  auto id=[&](V c){ rotate(c.begin(),min_element(c.begin(),c.end()),c.end()); auto it=ix.find(c); if(it==ix.end()) exit(3); return it->second; };
  // one clause per line; -0123: this cycle is banned, +0231: this cycle is legal
  vector<vector<pair<int,V>>> W; FILE*f=fopen(av[2],"r"); if(!f) return 2; char bf[65536];
  while(fgets(bf,sizeof bf,f)){ vector<pair<int,V>> w; for(char*t=strtok(bf," \n");t;t=strtok(0," \n")){ V c; for(char*q=t+1;*q;q++) c.push_back(*q-'0'); w.push_back({t[0]=='-'?-1:1,c}); } if(w.size()) W.push_back(w); }
  fclose(f);
  vector<V> cl, P; V g={0,1,2,3,4,5,6}; do P.push_back(g); while(next_permutation(g.begin(),g.end()));
  for(auto&w:W){ vector<V> o; for(auto&p:P){ V c; for(auto&x:w){ V d; for(int v:x.second) d.push_back(p[v]); c.push_back(x.first*id(d)); } sort(c.begin(),c.end()); o.push_back(c); }
    sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end()); cl.insert(cl.end(),o.begin(),o.end()); }
  sort(cl.begin(),cl.end()); cl.erase(unique(cl.begin(),cl.end()),cl.end());
  auto has=[&](const V&c,int a,int b){ for(size_t k=0;k<c.size();k++) if(c[k]==a&&c[(k+1)%c.size()]==b) return true; return false; };
  for(int a=0;a<N;a++)for(int b=0;b<N;b++) if(a!=b){ V c; for(size_t k=0;k<cy.size();k++) if(has(cy[k],a,b)) c.push_back(k+1); cl.push_back(c); }
  for(int h=-1;h<N;h++){ V c; for(size_t k=0;k<cy.size();k++){ bool in=h<0||count(cy[k].begin(),cy[k].end(),h); c.push_back(in?-(int)(k+1):(int)(k+1)); } cl.push_back(c); }
  int L=atoi(av[3]); V r; for(int i=0;i<L;i++) r.push_back(i); cl.push_back({id(r)});
  for(size_t k=0;k<cy.size();k++) if(has(cy[k],0,1)&&(int)cy[k].size()<L) cl.push_back({-(int)(k+1)});
  if(!strcmp(av[1],"build")){ f=fopen(av[4],"w"); fprintf(f,"p cnf %zu %zu\n",cy.size(),cl.size()); for(auto&c:cl){ for(int l:c) fprintf(f,"%d ",l); fprintf(f,"0\n"); } fclose(f); printf("L=%d cycles %zu clauses %zu\n",L,cy.size(),cl.size()); return 0; }
  unordered_map<long long,V> db; long long M=cl.size(), steps=0;
  auto get=[&](long long h)->const V*{ if(h<1) return nullptr; if(h<=M) return &cl[h-1]; auto it=db.find(h); return it==db.end()?nullptr:&it->second; };
  vector<char> val(2*cy.size()+2,0); auto X=[&](int l){return l>0?2*l:-2*l+1;}; f=fopen(av[4],"r"); if(!f) return 2; char*b=0; size_t bn=0;
  while(getline(&b,&bn,f)>0){ char*p=b; long long cid=strtoll(p,&p,10); while(*p==' ')p++;
    if(*p=='d'){ p++; for(;;){ long long q=strtoll(p,&p,10); if(!q)break; db.erase(q); } continue; }
    if(cid<=M){puts("bad clause number");return 1;}
    V c,tr; for(;;){ int l=strtol(p,&p,10); if(!l)break; if(abs(l)>(int)cy.size()){puts("extra variable");return 1;} c.push_back(l); }
    for(int l:c) if(!val[X(-l)]){ val[X(-l)]=1; tr.push_back(-l); }
    bool done=false; for(;;){ long long h=strtoll(p,&p,10); if(!h)break; const V*k=get(h); if(!k){puts("bad hint");return 1;}
      int un=0,ct=0; for(int l:*k) if(!val[X(-l)]){un=l;ct++;} if(!ct){done=true;break;} if(ct>1){puts("hint is not unit");return 1;}
      if(!val[X(un)]){ val[X(un)]=1; tr.push_back(un); } }
    for(int l:tr) val[X(l)]=0;
    if(!done){puts("step does not follow");return 1;} steps++;
    if(c.empty()){ printf("L=%d REFUTATION VERIFIED, %lld clauses, %lld steps\n",L,M,steps); return 0; }
    db[cid]=c; }
  puts("no empty clause"); return 1; }
