// glue T A.txt a B.txt|- b out.txt [filter] : A = parents of score<=a ; B = parents of score exactly b holding an even five-set.
// Pass 1 = AxA, pass 2 = pairs with at least one B. Every pair (diagonal too) on every canonical core.
// No pruning except the running count of bad pairs.  filter=1 keeps only pairs whose tips are two smallest deletions.
#include "sys.hpp"
struct Fl{ Key core,par; int s; bool b; bool operator<(const Fl&o)const{return tie(core,par)<tie(o.core,o.par);} bool operator==(const Fl&o)const{return core==o.core&&par==o.par;} };
int main(int c,char**v){ int T=atoi(v[1]),a=atoi(v[3]),bb=atoi(v[5]); int only=getenv("ONLY")?atoi(getenv("ONLY")):-1; bool filt=c>7&&atoi(v[7]); vector<Sys>P; vector<char>isB; for(auto&x:load(v[2]))if(score(x)<=a){P.push_back(x);isB.push_back(0);} size_t nA=P.size(); if(string(v[4])!="-")for(auto&x:load(v[4])){bool e;if(score(x,nullptr,&e)==bb&&e){P.push_back(x);isB.push_back(1);}}
 int n=P[0].n,k=n-1; printf("order %d T %d  A(<=%d)=%zu  B(=%d,even5)=%zu\n",n+1,T,a,nA,bb,P.size()-nA); vector<Fl>F;
#pragma omp parallel
 { vector<Fl>L; vector<Frame>fr;
#pragma omp for schedule(dynamic,64)
  for(size_t i=0;i<P.size();i++){ int s=score(P[i]); for(int t=0;t<n;t++){ Sys q=drop(P[i],t); Key ck=canon(q,&fr); for(auto&f:fr){ Frame g; g.rev=f.rev; for(int w=0;w<n;w++)g.to[w]= w==t?k:f.to[w-(w>t)]; Sys y=carry(P[i],g); Key pk; pk.fill(0); for(int u=0;u<n;u++){ int lo=u==0; int z=0; while(y.r[u][z]!=lo)z++; for(int j=0;j<n-1;j++)pk[u]=pk[u]<<4|y.r[u][(z+j)%(n-1)]; } L.push_back({ck,pk,s,(bool)isB[i]}); } } }
#pragma omp critical
  F.insert(F.end(),L.begin(),L.end()); }
 sort(F.begin(),F.end()); F.erase(unique(F.begin(),F.end()),F.end()); vector<size_t>st; for(size_t i=0;i<F.size();i++)if(!i||F[i].core!=F[i-1].core)st.push_back(i); st.push_back(F.size());
 unordered_map<Key,int,KH> H[2]; long pairs[2]={0,0},hits[2]={0,0};
#pragma omp parallel
 { unordered_map<Key,int,KH> h[2]; long pr[2]={0,0},hi[2]={0,0};
#pragma omp for schedule(dynamic,1)
  for(size_t q=0;q<st.size()-1;q++){ Sys core=unkey(F[st[q]].core,k); int cs=score(core);
   for(size_t A=st[q];A<st[q+1];A++){ Sys X=unkey(F[A].par,n); for(size_t B=A;B<st[q+1];B++){ int pass=F[A].b||F[B].b; pr[pass]++; if(only>=0&&pass!=only)continue; int base=F[A].s+F[B].s-cs; int R=T-base; if(R<0)continue; Sys Y=unkey(F[B].par,n);
     // rows at core vertices as linear orders starting at least core label; tips A=k,B=k+1
     int ga[12],gb[12]; vector<int>tie; uint8_t p[13][13]; Sys Z; Z.n=n+1; 
     for(int i=0;i<k;i++){ for(int j=0;j<n-1;j++){if(X.r[i][j]==k)ga[i]=j; if(Y.r[i][j]==k)gb[i]=j;} if(ga[i]==gb[i])tie.push_back(i); }
     auto build=[&](int i,int fl){ int t=0; for(int j=0,m=0;m<k-1;j++){ int w=core.r[i][m++]; Z.r[i][t++]=w; bool ha=ga[i]==m,hb=gb[i]==m; if(ha&&hb){Z.r[i][t++]=fl?k+1:k;Z.r[i][t++]=fl?k:k+1;} else if(ha)Z.r[i][t++]=k; else if(hb)Z.r[i][t++]=k+1; } for(int j=0;j<n;j++)p[i][Z.r[i][j]]=j; };
     auto tip=[&](int me,const Sys&S,int g){ int o=me==k?k+1:k; int t=0; for(int j=0;j<k;j++){ Z.r[me][t++]=S.r[k][j]; if(j==g)Z.r[me][t++]=o; } for(int j=0;j<n;j++)p[me][Z.r[me][j]]=j; };
     // order: untied vertices first, then tied
     int ord[12],m=0,nt; for(int i=0;i<k;i++)if(ga[i]!=gb[i])ord[m++]=i; nt=m; for(int i:tie)ord[m++]=i;
     for(int i=0;i<k;i++)build(i,0);
     for(int g=0;g<k;g++){ tip(k,X,g); for(int h2=0;h2<k;h2++){ tip(k+1,Y,h2);
       auto cnt=[&](int z){ int s=0; for(int j=0;j<z;j++)s+=badq(p,ord[j],ord[z],k,k+1); return s; };
       int b0=0; for(int z=1;z<nt&&b0<=R;z++)b0+=cnt(z); if(b0>R)continue;
       auto rec=[&](auto&&self,int z,int s)->void{ if(s>R)return; if(z==k){ hi[pass]++; int d[13]; int tot=score(Z,d); if(tot!=base+s){fprintf(stderr,"SCORE MISMATCH %d %d\n",tot,base+s);abort();} if(filt&&*min_element(d,d+n+1)<min(F[A].s,F[B].s))return; if(filt){int w=max(F[A].s,F[B].s);for(int i=0;i<k;i++)if(d[i]<w)return;} h[pass][canon(Z)]=tot; return; } for(int f=0;f<2;f++){build(ord[z],f);self(self,z+1,s+cnt(z));} };
       rec(rec,nt,b0); } } } } }
#pragma omp critical
  for(int z=0;z<2;z++){pairs[z]+=pr[z];hits[z]+=hi[z];for(auto&x:h[z])H[z].insert(x);} }
 for(int z=0;z<2;z++){ map<int,long>g; for(auto&x:H[z])g[x.second]++; printf("pass %d pairs %ld raw %ld classes %zu :",z+1,pairs[z],hits[z],H[z].size()); for(auto&x:g)printf(" %d=%ld",x.first,x.second); puts(""); }
 long onlysup=0; map<int,long>g; for(auto&x:H[1])if(!H[0].count(x.first)){onlysup++;g[x.second]++;} printf("found only by pass 2: %ld :",onlysup); for(auto&x:g)printf(" %d=%ld",x.first,x.second); puts("");
 for(int z=0;z<2;z++){ofstream q(string(v[6])+".p"+char('1'+z));for(auto&x:H[z])q<<str(unkey(x.first,n+1))<<"\n";}
 ofstream o(v[6]); for(auto&x:H[1])H[0].insert(x); vector<Key>K; for(auto&x:H[0])K.push_back(x.first); sort(K.begin(),K.end()); for(auto&x:K)o<<str(unkey(x,n+1))<<"\n"; printf("union %zu\n",K.size()); }
