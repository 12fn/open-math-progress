// Exact N_alpha(k,r) by a complete search of all avoiding words. Lemma 6 is tested on every one of them.
// usage: exact alphabet k r
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
typedef long long ll;
int al,k,r,n,best; unsigned char w[4096]; ll nodes,packs,packbad,mark_app,markbad,lim; bool over;
bool bad(){ // new suffix power or antipower
  for(int b=1;b*k<=n;b++){int m=b*(k-1),i=0;for(;i<m;i++)if(w[n-1-i]!=w[n-1-i-b])break;if(i==m)return true;}
  for(int b=1;b*r<=n;b++){bool dis=true;for(int i=0;i<r&&dis;i++)for(int j=i+1;j<r;j++)
     if(!memcmp(w+n-(i+1)*b,w+n-(j+1)*b,b)){dis=false;break;} if(dis)return true;}
  return false;}
void lemmas(){ int s=std::min(k,r);
  for(int L=k*(r-1);L<=n;L++){ // suffix of length L; all factors occur as suffixes of prefixes
    packs++;int p=1;for(;p<L;p++){if(!memcmp(w+n-L,w+n-L+p,L-p))break;}
    if(!(2*s*p>L))packbad++;
    for(int d=1;d<=n-L;d++)if(!memcmp(w+n-L,w+n-L-d,L)&&!(2*s*d>L))packbad++;
  }
  // marking hypothesis with the threshold on L: needs b>=L+g-1, rb<=n
  if(n>=r*k*(r-1))mark_app++;
}
void go(int mx){ nodes++; if(nodes>lim){over=true;return;} if(n>best)best=n; lemmas();
  for(int c=0;c<al&&c<=mx+1;c++){w[n++]=c;if(!bad())go(std::max(mx,c));n--;if(over)return;}}
int main(int c,char**v){al=atoi(v[1]);k=atoi(v[2]);r=atoi(v[3]);lim=c>4?atoll(v[4]):300000000LL;
  n=0;go(-1);double L=__builtin_log(2.0*r);int s=std::min(k,r);
  printf("al=%d k=%d r=%d %s N=%d nodes=%lld bound(1)=%.0f pack_tests=%lld bad=%lld nodes_with_n>=kr(r-1)=%lld\n",al,k,r,over?"UNFINISHED":"exact",best+1,nodes,4.0*k*r*(r-1)+1024.0*s*r*r*r*L,packs,packbad,mark_app);}
