// Randomised search for rows whose development is balanced at distances 1, 2 and 3. The proof does not use this program, only its results in
// ../checks/rows.txt. Output: v and the row without its first entry 0 and its last.
// usage: rows v count seconds seed fewest-exits-rule(0 or 1) node-limit
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
#include <algorithm>
#include <ctime>
using U=uint64_t;using namespace std;
int a[65],m,L,W;U mask;long nodes,lim;mt19937_64 R;
inline U rot(U s,int k){return ((s>>k)|(s<<(m-k)))&mask;}
int deep;
bool go(int i,U A,U B,U C){
 if(i==L-2){int x=a[i-1],y=a[i],z=a[i+1];return (B>>((x+y)%m)&1)&&(C>>((a[i-2]+x+y)%m)&1)&&(C>>((x+y+z)%m)&1)&&((a[i-2]-z)%m);}
 if(++nodes>lim)return false; if(i>deep)deep=i;
 int x=a[i-1],b=x+a[i-2];if(b>=m)b-=m;U o=A&rot(B,x)&rot(C,b);int n=0;pair<uint32_t,int> c[64];
 while(o){int y=__builtin_ctzll(o);o&=o-1;int u=x+y,v=b+y;if(u>=m)u-=m;if(v>=m)v-=m;
  if(W){U A2=A^(1ull<<y),B2=B^(1ull<<u),C2=C^(1ull<<v);int e=__builtin_popcountll(A2&rot(B2,y)&rot(C2,u));if(!e&&i<L-3)continue;c[n++]={(uint32_t)(e<<16)|(R()&0xffff),y};}
  else c[n++]={(uint32_t)(R()&0xffffff),y};}
 sort(c,c+n);
 for(int k=0;k<n;k++){int y=c[k].second,u=x+y,v=b+y;if(u>=m)u-=m;if(v>=m)v-=m;a[i]=y;if(go(i+1,A^(1ull<<y),B^(1ull<<u),C^(1ull<<v)))return true;if(nodes>lim)return false;}
 return false;}
int main(int c,char**v){int V=atoi(v[1]),want=atoi(v[2]);double sec=atof(v[3]);R.seed(atoi(v[4]));W=atoi(v[5]);long nl=atol(v[6]);m=V-1;L=m-1;mask=(1ull<<m)-1;int S=m%2?0:m/2;double t0=clock();int got=0;long tot=0;
 while(got<want&&(clock()-t0)/CLOCKS_PER_SEC<sec){int x=2+R()%(m-2),y=2+R()%(m-2);a[0]=x;a[1]=y;a[L-2]=m+1-y;a[L-1]=m+1-x;U A=mask-1,B=A,C=A;for(int i:{0,1,L-2,L-1})A&=~(1ull<<(a[i]%m));for(int j:{x+y,2*m+2-x-y,1+S})B&=~(1ull<<(j%m));for(int j:{1+S+x,1+S+m+1-x})C&=~(1ull<<(j%m));
  if(__builtin_popcountll(A)!=L-4||__builtin_popcountll(B)!=L-3||__builtin_popcountll(C)!=L-2)continue;nodes=0;lim=nl;bool g=go(2,A,B,C);tot+=nodes;if(g){printf("%d",V);for(int i=0;i<L;i++)printf(" %d",a[i]);puts("");fflush(stdout);got++;}}
 fprintf(stderr,"v=%d got %d time %.1f nodes %ld\n",V,got,(clock()-t0)/CLOCKS_PER_SEC,tot);}
