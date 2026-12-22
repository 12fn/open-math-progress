// One-vertex extension with averaged caps on nested subsets; no pair gluing at all.
#pragma once
#include "sys.hpp"
struct St{ u64 gaps, cyc; int mask; int f; bool operator<(const St&o)const{return tie(mask,gaps,cyc)<tie(o.mask,o.gaps,o.cyc);} bool operator==(const St&o)const{return mask==o.mask&&gaps==o.gaps&&cyc==o.cyc;} };
template<class F> void extend(const Sys&P,int budget,F out){ int n=P.n; int id[12][12]; int c=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)id[i][j]=id[j][i]=c++;
 // L[i][g] = row i read from just after gap g (new vertex between r[g-1] and r[g])
 static thread_local uint8_t bef[12][12][12]; // rank of w in L[i][g]
 for(int i=0;i<n;i++)for(int g=0;g<n-1;g++)for(int j=0;j<n-1;j++)bef[i][g][P.r[i][(g+j)%(n-1)]]=j;
 static thread_local u128 Mx[12][12],U1[12][12][12],U2[12][12][12];
 for(int i=0;i<n;i++)for(int g=0;g<n-1;g++){ u128 m=0; for(int j=0;j<n;j++)for(int k=j+1;k<n;k++)if(j!=i&&k!=i&&bef[i][g][j]<bef[i][g][k])m|=(u128)1<<id[j][k]; Mx[i][g]=m;
   for(int x=0;x<n;x++)if(x!=i){ u128 a=0,b=0; for(int k=0;k<n;k++)if(k!=i&&k!=x&&bef[i][g][x]<bef[i][g][k]){ if(k>i)a|=(u128)1<<id[i][k]; else b|=(u128)1<<id[i][k]; } U1[i][g][x]=a;U2[i][g][x]=b; } }
 vector<int>cap(n+1); cap[n]=budget; for(int s=n-1;s>=0;s--)cap[s]= s+1>=3 ? (s+1-3)*cap[s+1]/(s+1) : 0;
 vector<St>cur{{0,0,0,0}},nx;
 auto pc=[](u128 v){return __builtin_popcountll((u64)v)+__builtin_popcountll((u64)(v>>64));};
 for(int s=0;s<n;s++){ nx.clear(); u128 dummy=0;(void)dummy;
  for(const St&t:cur){ uint8_t cy[13]; for(int i=0;i<s;i++)cy[i]=(t.cyc>>(4*i))&15; u128 PS=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((t.mask>>i&1)&&(t.mask>>j&1))PS|=(u128)1<<id[i][j]; int np=s*(s-1)/2;
   for(int x=0;x<n;x++)if(!(t.mask>>x&1)){ u128 p1=0,p2=0; for(int i=0;i<n;i++)if(t.mask>>i&1){int g=(t.gaps>>(4*i))&15; p1|=U1[i][g][x];p2|=U2[i][g][x];}
     u128 A=p1&~p2&PS,B=p2&~p1&PS; u128 V=0; for(int i=0;i<s;i++)for(int j=i+1;j<s;j++)if(cy[i]<cy[j])V|=(u128)1<<id[cy[i]][cy[j]];
     for(int q=0;q<max(1,s);q++){ if(q){ int w=cy[q-1]; for(int i=0;i<s;i++)if(cy[i]!=w)V^=(u128)1<<id[w][cy[i]]; } // x sits just before cy[q]
       for(int g=0;g<n-1;g++){ int bad=np-pc((V&~Mx[x][g]&A)|(~V&Mx[x][g]&B)); if(t.f+bad>cap[s+1])continue;
         St y; y.mask=t.mask|1<<x; y.f=t.f+bad; y.gaps=t.gaps|(u64)g<<(4*x); uint8_t z[13]; int m=0; z[m++]=x; for(int i=0;i<s;i++)z[m++]=cy[(q+i)%s]; int o=min_element(z,z+m)-z; y.cyc=0; for(int i=0;i<m;i++)y.cyc|=(u64)z[(o+i)%m]<<(4*i); nx.push_back(y); } } } }
  sort(nx.begin(),nx.end()); nx.erase(unique(nx.begin(),nx.end()),nx.end()); swap(cur,nx); }
 for(const St&t:cur){ Sys X; X.n=n+1; for(int i=0;i<n;i++){ int g=(t.gaps>>(4*i))&15; X.r[i][0]=n; for(int j=0;j<n-1;j++)X.r[i][j+1]=P.r[i][(g+j)%(n-1)]; } for(int i=0;i<n;i++)X.r[n][i]=(t.cyc>>(4*i))&15; out(X,t.f); } }
