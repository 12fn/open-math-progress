/* Weak Sidon sets ("well-spread sets"): all sums of two DIFFERENT elements are different.
   len(n) = smallest possible (max - min) of an n-element weak Sidon set of integers.
   Exhaustive backtracking. Decision version
   When a new largest mark x is added to A, x is forbidden iff x = b + (c - a) with a,b,c in A distinct, c > a.
   (x + a = b + c). So after adding b, all b + d, d a positive difference of the set before b, are forbidden later,
   and also b' + (b - a) for b' in A, a in A, a != b', which is the same set b + (b' - a).
   Pruning: the last r+1 marks are again a weak Sidon set, so they need length >= len(r+1). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
/* bit d of D = difference d, bit d of F = position (last mark + d) forbidden; d<=254 */
typedef struct {u128 a,b;} W;  /* a: bits 0..127, b: 128..255 */
static inline W shr(W x,int s){W r; if(s==0) return x; if(s<128){r.a=(x.a>>s)|(x.b<<(128-s)); r.b=x.b>>s;} else {r.a=x.b>>(s-128); r.b=0;} return r;}
static inline W or_(W x,W y){W r={x.a|y.a,x.b|y.b};return r;}
static inline int bit(W x,int i){return i<128? (int)((x.a>>i)&1):(int)((x.b>>(i-128))&1);}
static int len[64], n, L, m[64]; static u64 nodes; 
/* k marks placed, last at pos m[k-1]; D differences; F forbidden offsets relative to last mark */
static int rec(int k, W D, W F){
  nodes++;
  if(k==n) return 1;
  int last=m[k-1], r=n-k;             /* r marks to place; the new mark plus the r-1 later ones need len[r] */
  int hi=L-len[r]-last;
  for(int g=1; g<=hi; g++){
    if(bit(F,g)) continue;
    int x=last+g; m[k]=x;
    W F2=or_(shr(F,g),D);             /* x + d, d in D */
    W D2=D; for(int i=0;i<k;i++){int d=x-m[i]; if(d<128) D2.a|=(u128)1<<d; else D2.b|=(u128)1<<(d-128);}
    if(rec(k+1,D2,F2)) return 1;
  }
  return 0;
}
int main(int c,char**v){ /* ./wsidon1 n L : is there an n-element weak Sidon set of length <= L ? */
  int N0=atoi(v[1]),L0=atoi(v[2]); int t[]={0,0,1,2,4,7,12,18,24,34,45,57,71,86,105}; for(int i=0;i<15;i++)len[i]=t[i];
  n=N0;L=L0; W z={0,0}; m[0]=0; int ok=rec(1,z,z); printf("n=%d length<=%d: %s nodes=%llu",n,L,ok?"FOUND":"NONE",nodes);
  if(ok)for(int i=0;i<n;i++)printf(" %d",m[i]); puts(""); return 0;}
