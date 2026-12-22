// Smallest span (max - min) of a k-element set in which all sums of two DIFFERENT elements are different, for k = 2, 3, ..., K.
// Usage: ./spans K M  (for the last size K the search stops at span M). Exhaustive. Written in the second session.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u;
struct B{u lo,hi;}; int L[40],k,M,a[40]; unsigned long long nodes; bool found;
static inline B shl(u A,int x){B r; r.lo=A<<x; r.hi= x? (A>>(128-x)):0; return r;}
void go(int i,u A,B S){ // elements a[0..i-1] placed, a[0]=0; place i-th
  if(found) return; nodes++;
  if(i==k){found=true;return;}
  int rem=k-i;                       // elements i..k-1 : span>=L[rem]
  int hi=M-L[rem], lo=max(a[i-1]+1,L[i+1]);
  for(int x=lo;x<=hi&&!found;x++){
    B t=shl(A,x); if((t.lo&S.lo)||(t.hi&S.hi)) continue;
    if(i==k-1 && a[1]>x-a[k-2]) continue; // reflection
    a[i]=x; go(i+1,A|((u)1<<x),B{S.lo|t.lo,S.hi|t.hi});
  }
}
int main(int c,char**v){int K=atoi(v[1]); L[0]=L[1]=0;
  for(k=2;k<=K;k++){ for(M=L[k-1]+1;;M++){found=false;nodes=0;a[0]=0; go(1,(u)1,B{0,0}); if(found)break; if(k==K&&M>=atoi(v[2])){printf("k=%d: none with span <= %d\n",k,M);return 0;} } L[k]=M; printf("k=%d span %d, so largest label >= %d ; subdivided K_%d has %d vertices; set:",k,M,M+1,k,k*(k+1)/2); for(int i=0;i<k;i++)printf(" %d",a[i]+1); puts(""); fflush(stdout);} }
