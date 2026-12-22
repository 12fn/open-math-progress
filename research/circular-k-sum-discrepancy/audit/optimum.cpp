// Written by the referee.
// D(n,k) exactly from the definition: smallest allowed deviation X such that a circular permutation with all window sums within X exists. X runs upward from 0; no lower bound is assumed.
#include <bits/stdc++.h>
using namespace std; int n,k,X,p[40];bool u[40];unsigned long long nd;
bool chk(int s){int d=2*s-k*(n+1);return d<=X&&d>=-X;}
bool go(int i,int s){nd++; if(i==n){ // wrap windows
    int w=s;for(int j=0;j<k-1;j++){w+=p[j]-p[n-k+j];if(!chk(w))return false;}return true;}
  for(int v=2;v<=n;v++)if(!u[v]){int w=s+v-(i>=k?p[i-k]:0);if(i>=k-1&&!chk(w))continue;u[v]=1;p[i]=v;bool r=go(i+1,w);u[v]=0;if(r)return true;}
  return false;}
int g(int a,int b){return b?g(b,a%b):a;}
int main(int c,char**v){int N=atoi(v[1]);for(n=5;n<=N;n++)for(k=2;2*k<n;k++)if(g(n,k)==1){nd=0;for(X=0;;X++){memset(u,0,sizeof u);u[1]=1;p[0]=1;if(go(1,1))break;}printf("%d %d %d %llu\n",n,k,X,nd);fflush(stdout);}}
