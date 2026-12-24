// literal game against the same mutated rules evaluated on integers
#include <bits/stdc++.h>
using namespace std;
struct Linear{long v;Linear(long x=0):v(x){}}; struct DFA{bool v;};
Linear operator+(Linear x,Linear y){return x.v+y.v;} Linear operator-(Linear x,Linear y){return x.v-y.v;}
DFA operator<=(Linear x,Linear y){return{x.v<=y.v};} DFA operator<(Linear x,Linear y){return{x.v<y.v};} DFA operator==(Linear x,Linear y){return{x.v==y.v};}
DFA operator&&(DFA x,DFA y){return{x.v&&y.v};} DFA operator||(DFA x,DFA y){return{x.v||y.v};} DFA operator!(DFA x){return{!x.v};}
DFA constant(bool b){return{b};} DFA even(Linear t){return{t.v%2==0};}
Linear a,b,c,d,k; int MS=-1,MD=0; int M(int i,int x){return i==MS?x+MD:x;}
#include "rules_mut.h"
int main(){ struct P{int q;long r[4];int k;bool loss;}; vector<P> data; // true losses on S-parity, s<=7
 for(int K=4;K<=17;K++){int h=K+1;set<array<int,4>>prev;for(int m=0;m<=7*h+4*K;m++){set<array<int,4>>cur;for(int w=0;4*w<=m;w++)for(int z=w;3*z<=m-w;z++)for(int y=z;2*y<=m-z-w;y++){array<int,4>x{m-w-z-y,y,z,w};int s=0,q=0;for(int i:x)s+=i/h,q=10*q+i/h;if(s>7)continue;bool win=false;for(int i=0;i<4&&!win;i++)if(x[i]>=h)for(int j=0;j<4;j++)if(i!=j){auto u=x;u[i]-=h;u[j]+=K;sort(u.rbegin(),u.rend());if(prev.count(u)){win=true;break;}}
   if(!win)cur.insert(x); if((m+K)&1)if(!(x[0]==x[1]&&x[2]==x[3]))data.push_back({q,{x[0]%h,x[1]%h,x[2]%h,x[3]%h},K,!win});}prev.swap(cur);}}
 fprintf(stderr,"%zu positions\n",data.size());
 int n;cin>>n; for(MS=-1;MS<n;MS++)for(MD=-1;MD<=1;MD+=2){long bad=0;for(auto&p:data){a=p.r[0];b=p.r[1];c=p.r[2];d=p.r[3];k=p.k;if(cases(p.q,p.k&1).v!=p.loss){bad=p.k;break;}}printf("%d %d %d\n",MS,MD,(int)bad);}}
