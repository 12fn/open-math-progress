#include <initializer_list>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using U=uint64_t;
int a[65],m,L;
U mask;
U rot(U s,int k){return ((s>>k)|(s<<(m-k)))&mask;}
bool go(int i,U A,U B,U C){
 if(i==L-2){
 int x=a[i-1],y=a[i],z=a[i+1];
 return (B>>((x+y)%m)&1) && (C>>((a[i-2]+x+y)%m)&1) && (C>>((x+y+z)%m)&1) && ((a[i-2]-z)%m);
 }
 int x=a[i-1],b=x+a[i-2]; if(b>=m)b-=m;
 U opts=A&rot(B,x)&rot(C,b);
 while(opts){
  int y=__builtin_ctzll(opts);opts&=opts-1;
  int u=x+y,v=b+y;if(u>=m)u-=m;if(v>=m)v-=m;
  a[i]=y;
  if(go(i+1,A^(1ull<<y),B^(1ull<<u),C^(1ull<<v)))return true;
 }
 return false;
}
int main(int argc,char**argv){
 for(m=atoi(argv[1]);m<=atoi(argv[2])&&m<64;m++){
 L=m-1;mask=(1ull<<m)-1;
 int S=m%2?0:m/2;
 for(int x=2;x<m;x++)for(int y=2;y<m;y++){
 a[0]=x;a[1]=y;a[L-2]=m+1-y;a[L-1]=m+1-x;
 U A=mask-1,B=A,C=A;
 for(int i:{0,1,L-2,L-1}) A&=~(1ull<<a[i]);
 for(int j:{x+y,2*m+2-x-y,1+S}) B&=~(1ull<<(j%m));
 for(int j:{1+S+x,1+S+m+1-x}) C&=~(1ull<<(j%m));
 if(__builtin_popcountll(A)!=L-4||__builtin_popcountll(B)!=L-3||__builtin_popcountll(C)!=L-2)continue;
 if(go(2,A,B,C)){
 printf("%d",m+1);for(int i=0;i<L;i++)printf(" %d",a[i]);puts("");fflush(stdout);goto next;
 }
 }
 next:;
 }
}
