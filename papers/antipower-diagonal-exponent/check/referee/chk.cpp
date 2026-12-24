// The word of Section 4 with free small parameters r, a, E, H, F.
// usage: chk r a E H F seed maxrounds mode
//  mode 0: random phases, count bad (start,width) pairs, no repair
//  mode 1: resample tiles touching the first bad window until none is left. mode 2, 3: phases all 0, or 0 and 1
// Checks: every start and every width for r-antipowers (hash classes, each used equality
// confirmed letter by letter), every period for r-powers (letter by letter).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <unordered_map>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
static const u64 P=(1ULL<<61)-1; static u64 mul(u64 a,u64 b){u128 t=(u128)a*b;u64 x=(u64)(t&P)+(u64)(t>>61);return x>=P?x-P:x;}
int r;long a,E;int H;long F; struct Tile{long s,len,p,ph;int lev;}; vector<Tile> T; vector<char> w; long pos=0;
void tree(int h){ if(h>0)tree(h-1); long p=a<<(2*h); T.push_back({pos,E*p,p,0,h}); pos+=E*p; if(h>0)tree(h-1);}
void fillt(const Tile&t){const char*hd="0111110";for(int i=0;i<7;i++)w[t.s+i]=hd[i]-'0';
 for(long i=7;i<t.len;i++){long q=(t.ph+i-7)%t.p; w[t.s+i]=(q%a==0||q==t.p-1);} }
long power(int k){long n=w.size();for(long d=1;d*k<=n;d++){long need=(k-1)*d,i=0;
  // find run of need consecutive matches w[i]==w[i+d]
  while(i+need+d<=n){long j=i+need-1;while(j>=i&&w[j]==w[j+d])j--; if(j<i)return d; i=j+1;}}return 0;}
vector<u64> hp,pw; u64 B;
struct Bad{long s,b;};
// open addressing table keyed by hash -> last index
int main(int c,char**v){r=atoi(v[1]);a=atol(v[2]);E=atol(v[3]);H=atoi(v[4]);F=atol(v[5]);unsigned seed=atoi(v[6]);long mr=atol(v[7]);int mode=atoi(v[8]);
 for(int i=0;i<F;i++)tree(H); long n=pos;w.assign(n,0);mt19937_64 g(seed);B=g()%P;
 for(auto&t:T){t.ph=mode==2?0:mode==3?(long)(g()%2):g()%t.p;fillt(t);} hp.assign(n+1,0);pw.assign(n+1,1);
 for(long i=0;i<n;i++)pw[i+1]=mul(pw[i],B);
 long cap=1;while(cap<4*(n+4))cap<<=1; 
 vector<u64> key; vector<long> val; vector<int> stamp; int st=0; long tc=1<<12; key.resize(tc);val.resize(tc);stamp.assign(tc,0);
 long rounds=0,cnt=0;Bad first; long bmax=n/r, startb=1; vector<long> bylev;
 while(1){ for(long i=0;i<n;i++){u64 x=mul(hp[i],B)+w[i]+1;hp[i+1]=x>=P?x-P:x;}
  cnt=0;first={-1,-1}; long clean=0;
  for(long z=0;z<bmax;z++){long b=(startb-1+z)%bmax+1; long m0=n/b; while(tc<4*m0){tc*=2;key.assign(tc,0);val.assign(tc,0);stamp.assign(tc,0);st=0;}
   bool hit=false;
   for(long s=0;s<b&&s+b*r<=n;s++){st++; long left=-1; // greatest index with later duplicate among processed
     long m=(n-s)/b; for(long j=0;j<m;j++){long x=s+j*b;u64 h=hp[x+b]+P-mul(hp[x],pw[b]);if(h>=P)h-=P;
       long q=(h*0x9E3779B97F4A7C15ULL)>>20&(tc-1);while(stamp[q]==st&&key[q]!=h)q=(q+1)&(tc-1);
       if(stamp[q]==st){long o=val[q]; if(o>left&&o>j-r){ if(memcmp(&w[s+o*b],&w[x],b)){puts("HASH COLLISION");return 3;} left=o;}} else {stamp[q]=st;key[q]=h;}
       val[q]=j;
       if(j>=r-1&&left<j-r+1){cnt++; if(first.s<0)first={s+(j-r+1)*b,b}; hit=true; if(mode==1)goto fix;}
     }}
   (void)hit; }
  if(mode!=1||first.s<0)break;
  fix: if(++rounds>mr)break; startb=first.b;
  for(auto&t:T)if(t.s<first.s+first.b*r&&t.s+t.len>first.s){t.ph=g()%t.p;fillt(t);} }
 long pd=power(r);
 printf("r=%d a=%ld E=%ld H=%d F=%ld n=%ld tiles=%zu rounds=%ld bad=%ld first=(%ld,%ld) powerperiod=%ld n/r^2=%.3f n/r^3=%.5f\n",r,a,E,H,F,n,T.size(),rounds,cnt,first.s,first.b,pd,n/(double)r/r,n/(double)r/r/r);
 if(n<20000){FILE*f=fopen("last.word","w");for(char x:w)fputc('0'+x,f);fclose(f);} }
