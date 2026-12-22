// Enumerate partial cross-edge matrices up to symmetries of two binary trees.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U B(int x){return U(1)<<x;}
int pc(U x){return __builtin_popcountll(x);}
int first(U x){return __builtin_ctzll(x);}
#define LOOP(i,m) for(U i##bits=(m),i;i##bits && ((i=first(i##bits)),true);i##bits&=i##bits-1)
U adj[40];
void toggle(int i,int j){adj[i]^=B(j); adj[j]^=B(i);}
U near6(int i){
 U seen=B(i),front=seen;
 for(int d=0;d<6;d++){
  U nb=0;
  LOOP(j,front)nb|=adj[j];
  front=nb&~seen; seen|=front;
 }
 return seen;
}
