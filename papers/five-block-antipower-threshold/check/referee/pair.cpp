// Referee: literal check of the case tree for concrete k. All words of length n=6k+4 with two neighbouring maximal alternating
// runs, the first of length L in {K-1,K}, gap g in {0,1}, the second of length M with 4K/7<=M<=K. Reversal/complement wlog.
// usage: pair k [num den]   (M >= num*K/den, default 4/7)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <set>
#include <string>
typedef uint64_t u64; typedef unsigned __int128 u128;
static int k,n; static u64 a[64]; static u64 nodes,leaves; static std::set<std::string> S;
static inline int bit(int i){return a[i>>6]>>(i&63)&1;}
static inline void put(int i,int v){a[i>>6]=(a[i>>6]&~(1ULL<<(i&63)))|((u64)v<<(i&63));}
static inline u128 get(int i,int b){ // b<=128 bits from position i
  int q=i>>6,r=i&63; u128 x=a[q]|((u128)a[q+1]<<64); if(r) x=(x>>r)|((u128)a[q+2]<<(128-r));
  return b==128?x:x&((((u128)1)<<b)-1);}
static bool eqrange(int i,int j,int len){ while(len>0){int c=len<128?len:128; if(get(i,c)!=get(j,c))return false; i+=c;j+=c;len-=c;} return true;}
static bool okR(int lo,int hi){ int L=hi-lo; // word is [lo,hi), letter hi-1 is new
  for(int p=1;p*k<=L;p++) if(bit(hi-1)==bit(hi-1-p)&&eqrange(hi-k*p,hi-(k-1)*p,(k-1)*p))return false;
  for(int b=3;5*b<=L;b++){u128 B[5];for(int j=0;j<5;j++)B[j]=get(hi-(j+1)*b,b);
    bool e=false;for(int i=0;i<5&&!e;i++)for(int j=i+1;j<5;j++)if(B[i]==B[j]){e=true;break;} if(!e)return false;}
  return true;}
static bool okL(int lo,int hi){ int L=hi-lo;
  for(int p=1;p*k<=L;p++) if(bit(lo)==bit(lo+p)&&eqrange(lo,lo+p,(k-1)*p))return false;
  for(int b=3;5*b<=L;b++){u128 B[5];for(int j=0;j<5;j++)B[j]=get(lo+j*b,b);
    bool e=false;for(int i=0;i<5&&!e;i++)for(int j=i+1;j<5;j++)if(B[i]==B[j]){e=true;break;} if(!e)return false;}
  return true;}
static int s0,s1;
static void rec(int lo,int hi,bool cl,bool cr){
  nodes++;
  if(hi-lo==n){leaves++;std::string s;for(int i=lo;i<hi;i++)s+=char('0'+bit(i));S.insert(s);return;}
  if(cl&&cr)return;
  bool left = !cl && (cr || (s0-lo)<=(hi-s1));
  if(left){ if(!cr) rec(lo,hi,true,cr); for(int c=0;c<2;c++){put(lo-1,c); if(okL(lo-1,hi))rec(lo-1,hi,cl,cr);} }
  else { if(!cl) rec(lo,hi,cl,true); for(int c=0;c<2;c++){put(hi,c); if(okR(lo,hi+1))rec(lo,hi+1,cl,cr);} }
}
int main(int c,char**v){k=atoi(v[1]);n=6*k+4;int K=2*k-1,num=c>2?atoi(v[2]):4,den=c>3?atoi(v[3]):7; if((n+1)/5>128)return 1;
 int seedbad=0,seeds=0;
 for(int L=K-1;L<=K;L++)for(int g=0;g<2;g++)for(int M=(num*K+den-1)/den;M<=K;M++){
  s0=1000;int x=0;put(s0,0);int e=s0+1;for(;e<s0+L;e++){x^=1;put(e,x);} for(int i=0;i<=g;i++)put(e++,x); for(int i=1;i<M;i++){x^=1;put(e++,x);} s1=e; seeds++;
  if(s1-s0>n)continue; bool ok=true; for(int h=s0+1;h<=s1&&ok;h++)ok=okR(s0,h); if(!ok){seedbad++;continue;}
  // maximality: forced defects at both outer ends (or the end is closed there)
  for(int m=0;m<4;m++){ bool cl=m&1,cr=m&2; int lo=s0,hi=s1; if(!cl){lo--;put(lo,bit(s0)); if(!okL(lo,hi))continue;} if(!cr){hi++;put(hi-1,bit(s1-1)); if(!okR(lo,hi))continue;} if(hi-lo<=n)rec(lo,hi,cl,cr);} }
 std::set<std::string> C=S,E; for(auto&s:S){std::string t=s;for(auto&ch:t)ch^=1;C.insert(t);std::string r(s.rbegin(),s.rend());C.insert(r);for(auto&ch:r)ch^=1;C.insert(r);}
 if(k%10==5)for(int al=1;al<=4;al++)for(int m=0;m<8;m++){std::string f;for(int i=0;i<3;i++)f+=char('0'+(m>>i&1));std::string t=f.substr(0,al-1)+"0";for(int j=0;j<3;j++){for(int i=0;i<k-1;i++)t+="01";t+="00";}t+=f.substr(al-1);E.insert(t);for(auto&ch:t)ch^=1;E.insert(t);}
 printf("k=%d seeds=%d (already bad %d) nodes=%llu survivors=%zu expected=%zu match=%d\n",k,seeds,seedbad,(unsigned long long)nodes,C.size(),E.size(),(int)(C==E));}
