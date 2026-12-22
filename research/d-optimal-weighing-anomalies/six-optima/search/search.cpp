#include "trees.h"
// minimize left labels after each column permutation by sorting row subtrees
U tab[128][256];
void init(){
 for(int g=0;g<128;g++)for(int m=0;m<256;m++)
  LOOP(i,m){
   int j=i^(g&1?4:0)^(g&(2<<(i/4))?2:0)^(g&(8<<(i/2))?1:0);
   tab[g][m]|=B(j);
  }
}
U canon(U a){
 U best=~0ULL;
 for(int g=0;g<128;g++){
  U t[8];
  for(int i=0;i<8;i++) t[i]=tab[g][a>>(8*i)&255];
  for(int l=1;l<=4;l*=2)for(int i=0;i<8;i+=2*l)
   t[i]=(min(t[i],t[i+l])<<(8*l))|max(t[i],t[i+l]);
  best=min(best,t[0]);
 }
 return best;
}
int main(){
 init();
 toggle(0,1);
 for(int i=2;i<30;i++)toggle(i,(i-2)/2);
 // leaves 14..21 and 22..29
 set<U> cur{0};
 for(int k=0;!cur.empty();k++){
  cerr<<k<<' '<<cur.size()<<endl;
  set<U> next;
  for(U a:cur){
   cout<<k<<' '<<a<<'\n';
   LOOP(b,a)toggle(14+b/8,22+b%8);
   for(int i=14;i<22;i++)if(pc(adj[i])<3){
    U forbid=near6(i);
    for(int j=22;j<30;j++)if(pc(adj[j])<3 && !(forbid&B(j)))
     next.insert(canon(a|B(8*(i-14)+j-22)));
   }
   LOOP(b,a)toggle(14+b/8,22+b%8);
  }
  cur.swap(next);
 }
 return 0;
}
