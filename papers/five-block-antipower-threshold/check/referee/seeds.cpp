// Referee: for one k>=11, all binary words of length n=6k+4 containing X^(k-1), |X|=1,2,3 (up to complement),
// avoiding k-powers and 5-antipowers. Longer flank first (the seed set is closed under reversal).
// usage: seeds k [target n]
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
static void recL(int lo,int hi){ nodes++;
  if(hi-lo==n){leaves++;std::string s;for(int i=lo;i<hi;i++)s+=char('0'+bit(i));S.insert(s);std::string r(s.rbegin(),s.rend());S.insert(r);return;}
  for(int c=0;c<2;c++){put(lo-1,c); if(okL(lo-1,hi))recL(lo-1,hi);} }
static void recR(int hi){ nodes++; int r=hi-s1,l=n-(hi-s0); if(r>=l)recL(s0,hi); if(!l)return;
  for(int c=0;c<2;c++){put(hi,c); if(okR(s0,hi+1))recR(hi+1);} }
int main(int c,char**v){k=atoi(v[1]);n=c>2?atoi(v[2]):6*k+4; if(n/5>128||n>1200)return 1;
 const char*seeds[]={"0","01","001","010","100"}; printf("k=%d n=%d",k,n);
 for(auto s:seeds){int p=std::string(s).size(); u64 l0=leaves,n0=nodes; s0=1500;s1=s0+p*(k-1); for(int i=s0;i<s1;i++)put(i,s[(i-s0)%p]-'0');
  bool ok=true; for(int h=s0+1;h<=s1;h++)ok&=okR(s0,h); if(!ok)puts("bad seed!"); recR(s1); printf("  %s:%llu leaves/%llu nodes",s,(unsigned long long)(leaves-l0),(unsigned long long)(nodes-n0));fflush(stdout);}
 // expected set: the 64 words of the theorem
 std::set<std::string> C=S,E; for(auto&s:S){std::string t=s;for(auto&ch:t)ch^=1;C.insert(t);}
 if(k%10==5&&n==6*k+4)for(int al=1;al<=4;al++)for(int m=0;m<8;m++){std::string f;for(int i=0;i<3;i++)f+=char('0'+(m>>i&1));std::string t=f.substr(0,al-1)+"0";for(int j=0;j<3;j++){for(int i=0;i<k-1;i++)t+="01";t+="00";}t+=f.substr(al-1);E.insert(t);for(auto&ch:t)ch^=1;E.insert(t);}
 std::string W="0000";for(int j=0;j<3;j++){for(int i=0;i<k-1;i++)W+="01";W+="00";}
 printf("  distinct=%zu expected=%zu match=%d",C.size(),E.size(),(int)(C==E)); if(C.size())printf(" lexmin=Riasat:%d",(int)(*C.begin()==W)); puts("");}
