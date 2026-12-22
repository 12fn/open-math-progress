// One-vertex extension with averaged caps on nested subsets; no pair gluing at all.
#pragma once
#include "sys.hpp"
struct St{ u64 gaps, cyc; int mask; int f; bool operator<(const St&o)const{return tie(mask,gaps,cyc)<tie(o.mask,o.gaps,o.cyc);} bool operator==(const St&o)const{return mask==o.mask&&gaps==o.gaps&&cyc==o.cyc;} };
static bool onlyMin=false; // demand that P is a smallest deletion: bad new triples at i <= budget - (bad sets of P at i)
template<class F> void extend(const Sys&P,int budget,F out){ int n=P.n; int id[12][12]; int c=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)id[i][j]=id[j][i]=c++;
 // L[i][g] = row i read from just after gap g (new vertex between r[g-1] and r[g])
 static thread_local uint8_t bef[12][12][12]; // rank of w in L[i][g]
 for(int i=0;i<n;i++)for(int g=0;g<n-1;g++)for(int j=0;j<n-1;j++)bef[i][g][P.r[i][(g+j)%(n-1)]]=j;
 static thread_local u128 Mx[12][12],U1[12][12][12],U2[12][12][12];
 for(int i=0;i<n;i++)for(int g=0;g<n-1;g++){ u128 m=0; for(int j=0;j<n;j++)for(int k=j+1;k<n;k++)if(j!=i&&k!=i&&bef[i][g][j]<bef[i][g][k])m|=(u128)1<<id[j][k]; Mx[i][g]=m;
   for(int x=0;x<n;x++)if(x!=i){ u128 a=0,b=0; for(int k=0;k<n;k++)if(k!=i&&k!=x&&bef[i][g][x]<bef[i][g][k]){ if(k>i)a|=(u128)1<<id[i][k]; else b|=(u128)1<<id[i][k]; } U1[i][g][x]=a;U2[i][g][x]=b; } }
 vector<int>cap(n+1); cap[n]=budget; for(int s=n-1;s>=0;s--)cap[s]= s+1>=3 ? (s+1-3)*cap[s+1]/(s+1) : 0;
 u128 touch[12]; for(int i=0;i<n;i++){touch[i]=0;for(int j=0;j<n;j++)if(j!=i)touch[i]|=(u128)1<<id[i][j];}
 auto pc=[](u128 v){return __builtin_popcountll((u64)v)+__builtin_popcountll((u64)(v>>64));};
 // Depth first; S+x is reached only from S = (S+x) minus its member lying in most bad triples (ties: least label). Each solution is met once.
 int gp[12]; int lim[12]; { int d[13]; int b=score(P,d); for(int i=0;i<n;i++)lim[i]=onlyMin?budget-(b-d[i]):999; for(int i=0;i<n;i++)if(lim[i]<0)return; }
 auto rec=[&](auto&&self,int s,int mask,const uint8_t*cy,int f,const int*inc,u128 PS)->void{
  if(s==n){ Sys X; X.n=n+1; for(int i=0;i<n;i++){ X.r[i][0]=n; for(int j=0;j<n-1;j++)X.r[i][j+1]=P.r[i][(gp[i]+j)%(n-1)]; } for(int i=0;i<n;i++)X.r[n][i]=cy[i]; out(X,f); return; }
  int np=s*(s-1)/2;
  for(int x=0;x<n;x++)if(!(mask>>x&1)){ u128 p1=0,p2=0; for(int i=0;i<n;i++)if(mask>>i&1){p1|=U1[i][gp[i]][x];p2|=U2[i][gp[i]][x];}
     u128 A=p1&~p2&PS,B=p2&~p1&PS; int un=np-pc(A|B); if(f+un>cap[s+1])continue; u128 V=0; for(int i=0;i<s;i++)for(int j=i+1;j<s;j++)if(cy[i]<cy[j])V|=(u128)1<<id[cy[i]][cy[j]];
     for(int q=0;q<max(1,s);q++){ if(q)V^=touch[cy[q-1]]&PS; 
       for(int g=0;g<n-1;g++){ u128 bad=PS&~((V&~Mx[x][g]&A)|(~V&Mx[x][g]&B)); int nb=pc(bad); if(f+nb>cap[s+1]||nb>lim[x])continue; int ni[12]; bool ok=true; ni[x]=nb;
         for(int j=0;j<n&&ok;j++)if(mask>>j&1){ ni[j]=inc[j]+pc(bad&touch[j]); if(ni[j]>lim[j]||ni[j]>nb||(ni[j]==nb&&j<x))ok=false; } if(!ok)continue;
         uint8_t z[13]; z[0]=x; for(int i=0;i<s;i++)z[i+1]=cy[(q+i)%s]; gp[x]=g; u128 P2=PS; for(int j=0;j<n;j++)if(mask>>j&1)P2|=(u128)1<<id[x][j]; self(self,s+1,mask|1<<x,z,f+nb,ni,P2); } } } };
 int inc0[12]={0}; uint8_t c0[13]={0}; rec(rec,0,0,c0,0,inc0,0); }
