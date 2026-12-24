// Direct solution of the game for k = argv[1..2], compared with the table for every position with quotient sum s<=7.
#include <bits/stdc++.h>
#include "table.h"
using namespace std; int MUT=0;
struct B{bool v; static B constant(bool x){return{x};} B operator&(B o)const{return{v&&o.v};} B operator|(B o)const{return{v||o.v};} B operator!()const{return{!v};}};
struct N{long v; explicit N(long x=0):v(x){} N operator+(N o)const{return N(v+o.v);} N operator-(N o)const{return N(v-o.v);}};
B le(N a,N b){return{a.v<=b.v};} B lt(N a,N b){return{a.v<b.v};} B eq(N a,N b){return{a.v==b.v};} B ev(N a){return{(a.v%2)==0};}
typedef unsigned long long U;
int main(int c,char**v){
 int k0=atoi(v[1]),k1=atoi(v[2]); if(c>3)MUT=atoi(v[3]);
 for(int k=k0;k<=k1;k++){ int h=k+1; int top=max({11*k+7,9*k+30,60}); // quotient sum <= 7 forces total <= 11k+7
  // a layer of losses is stored by its three smallest entries, since the total gives the fourth
  auto key=[&](array<int,4>x){sort(x.begin(),x.end()); return ((U)x[0]*400+x[1])*400+x[2];}; // three smallest
  unordered_set<U> prev; long cmp=0,bad=0,sLoss=0,tLoss=0; int thr=-1; int lastUnp=-1; string ex; vector<int> cnt; vector<char> pairedOnly(top+1);
  Tab<N,B> t{N(k)}; bool maxOnly=true; long badlayers=0;
  auto inS=[&](array<int,4>x){sort(x.rbegin(),x.rend()); int q[4];N r[4];for(int i=0;i<4;i++){q[i]=x[i]/h;r[i]=N(x[i]%h);} return t.S(q,r[0],r[1],r[2],r[3]).v;};
  for(int m=0;m<=top;m++){ unordered_set<U> cur; bool unp=false,misspair=false,anyN=false;
   for(int A=(m+3)/4;A<=m;A++)for(int b=0;b<=min(A,m-A);b++)for(int C=0;C<=min(b,m-A-b);C++){int D=m-A-b-C;if(D>C)continue;
     array<int,4>x{A,b,C,D}; bool win=false;
     for(int i=0;i<4&&!win;i++)if(x[i]>=h)for(int j=0;j<4;j++)if(j!=i){auto y=x;y[i]-=h;y[j]+=k;if(prev.count(key(y))){win=true;break;}}
     bool P=!win; if(P)cur.insert(key(x)); else anyN=true;
     bool pr=(A==b&&C==D); if(P&&!pr)unp=true; if(!P&&pr)misspair=true;
     int s=A/h+b/h+C/h+D/h;
     if(s<=7&&k>=4){cmp++; bool f;
       if((m^k)&1)f=inS(x),sLoss+=P; else {tLoss+=P; f=true; for(int i=0;i<4;i++)if(x[i]>=h)for(int j=0;j<4;j++)if(j!=i){auto y=x;y[i]-=h;y[j]+=k;if(inS(y))f=false;}}
       if(f!=P){bad++; if(ex.empty())ex="("+to_string(A)+","+to_string(b)+","+to_string(C)+","+to_string(D)+") game P="+to_string(P);}}
   }
   if(misspair){puts("PAIRED POSITION IS N");return 1;}
   if(cur.empty()&&thr<0&&m>0)thr=m;
   if(m%2==0&&unp)lastUnp=m;
   prev.swap(cur);
  }
  printf("k=%d top=%d threshold=%d lastUnpairedEven=%d (8k+4=%d) compared=%ld Sloss=%ld Tloss=%ld mismatches=%ld %s\n",k,top,thr,lastUnp,8*k+4,cmp,sLoss,tLoss,bad,ex.c_str());fflush(stdout);
 }}
