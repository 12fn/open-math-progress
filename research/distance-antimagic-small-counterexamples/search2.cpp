// Second session: K different labels in 1..N, all pair sums different AND no pair sum equal to a label of the set. Usage: ./search2 13 104
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u; int L[]={0,0,1,2,4,7,12,18,24,34,45,57,71,0}; int K,N,a[20]; unsigned long long nodes,sol;
struct B{u lo,hi;}; static inline B shl(u A,int x){B r; r.lo=A<<x; r.hi=x?(A>>(128-x)):0; return r;}
void go(int i,u A,B S){ nodes++; if(i==K){ if(!sol){for(int j=0;j<K;j++)printf("%d ",a[j]);puts("");} sol++; return;}
  int hi=N-L[K-i], lo=i?a[i-1]+1:1;
  for(int x=lo;x<=hi;x++){ if((S.lo>>x)&1) continue;           // x is a sum of two earlier labels (x<=127)
    B t=shl(A,x); if((t.lo&S.lo)||(t.hi&S.hi)) continue; a[i]=x; go(i+1,A|((u)1<<x),B{S.lo|t.lo,S.hi|t.hi}); if(sol) return; } }
int main(int c,char**v){K=atoi(v[1]);N=atoi(v[2]);go(0,0,B{0,0});printf("K=%d N=%d solutions %s nodes %llu\n",K,N,sol?"FOUND":"none",nodes);}
