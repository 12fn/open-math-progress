// Written by the referee: maximum number of missing edges = max size of a set M with (i) every copy meets M, (ii) each e in M has a copy C with C∩M={e}.
// No symmetry breaking. argv: n target  -> decide whether |M|>=target exists. Branch variable: undecided edge in most live copies.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B;
int n,E,T,id[20][20]; vector<B> C; vector<vector<int>> in; unsigned long long nodes=0; B best=0; int bestm=0;
int pc(B x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int low(B x){unsigned long long a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((unsigned long long)(x>>64));}
bool prop(B&P,B&M,B All){ for(;;){ B P0=P,M0=M; if(E-pc(P)<T)return false;
   for(B c:C) if(!(c&M)){ B u=c&~P; if(!u)return false; if(!(u&(u-1)))M|=u; }
   B rest=All&~P; for(B r=rest;r;r&=r-1){int e=low(r);B b=(B)1<<e;int k=0;B I=All;for(int ci:in[e]){B c=C[ci]&~b;if(c&M)continue;k++;I&=c;}
      if(!k){ if(M&b)return false; P|=b;} else if(M&b)P|=I; if(P&M)return false;}
   if(P==P0&&M==M0)return true; } }
void go(B P,B M,B All){ nodes++; if(!prop(P,M,All))return; B U=All&~P&~M; if(!U){ if(pc(M)>=T){best=M;bestm=pc(M);T=bestm+1;printf("found missing=%d edges=%d\n",bestm,E-bestm);} return;}
  int be=-1,bs=-1; for(B u=U;u;u&=u-1){int e=low(u),s=0;for(int ci:in[e]){B c=C[ci];if(!(c&M))s+=4+3*pc(c&P);else if(pc(c&M)==1)s+=1;} if(s>bs)bs=s,be=e;}
  B b=(B)1<<be; go(P,M|b,All); go(P|b,M,All); }
int main(int c,char**v){ n=atoi(v[1]);T=atoi(v[2]); E=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)id[i][j]=id[j][i]=E++;
  int pe[5][2]={{0,4},{1,2},{3,8},{5,6},{7,9}}; set<pair<unsigned long long,unsigned long long>> S;
  for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==10){vector<int>x;for(int i=0;i<n;i++)if(m>>i&1)x.push_back(i);for(int r=0;r<10;r++){B b=0;for(auto&e:pe)b|=(B)1<<id[x[(e[0]+r)%10]][x[(e[1]+r)%10]];S.insert({(unsigned long long)(b>>64),(unsigned long long)b});}}
  for(auto&s:S)C.push_back(((B)s.first<<64)|s.second); in.resize(E); for(int i=0;i<(int)C.size();i++)for(int e=0;e<E;e++)if(C[i]>>e&1)in[e].push_back(i);
  printf("n=%d pairs=%d copies=%zu\n",n,E,C.size()); B All=(((B)1)<<E)-1; go(0,0,All);
  printf("nodes=%llu  max missing=%d => min edges=%d\n",nodes,bestm,E-bestm); if(bestm){printf("missing:");for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(best>>id[i][j]&1)printf(" %d,%d",i,j);puts("");} }
