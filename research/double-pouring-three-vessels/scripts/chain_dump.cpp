// Witness sets along a 2-adic chain n_e = q * 2^e (q odd), computed exactly by lifting.
//   M_e = M_q + e where 5*2^(M_q) < q <= 5*2^(M_q+1).   "D-safe" = positive entries and no state with two equal
//   entries reachable within D pouring steps (so D-safe => not (D+1)-pourable).
//   W_e^(i) = set of (M_e + i)-safe states of sum n_e   (i = 0: the witnesses needed by Conjecture 17 at n_e).
// Exact recursion (proof.md, Section 7):  a D-safe state of sum 2m is either 2w with w D-safe of sum m, or has
// exactly two odd entries p<p'; pouring p into p' gives 2w with w (D-1)-safe of sum m.  Hence
//   W_{e+1}^(i) = 2*W_e^(i+1)  u  { s' in Lift(w) : w in W_e^(i), s' is (M_{e+1}+i)-safe },
// Lift(w) = states obtained from 2w by halving an entry 2p (p odd) and adding p to another entry.
// Safety of candidates is decided by exhaustive memoised search (scale-invariant: common factors 2 are removed,
// sums equal to q are looked up in an exact table).
// usage: chain q E [maxnodes]    prints |W_e^(0)| (unordered states) for e = 0..E and one example.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <set>
#include <array>
using namespace std;
typedef uint64_t u64; typedef array<u64,3> St;
static u64 q; static int Mq; static vector<unsigned char> tab; // d for sum q
static inline void srt(St&s){ if(s[0]>s[1])swap(s[0],s[1]); if(s[1]>s[2])swap(s[1],s[2]); if(s[0]>s[1])swap(s[0],s[1]); }
static unordered_map<u64,uint16_t> memo; // key -> lo | hi<<8 : safe for D<=lo, unsafe for D>=hi
static u64 nodes=0, maxnodes=4000000000ULL;
static bool safe(St s,int D){
  srt(s); if(s[0]==0||s[0]==s[1]||s[1]==s[2]) return false; if(D<=0) return true;
  while(((s[0]|s[1]|s[2])&1)==0){ s[0]>>=1;s[1]>>=1;s[2]>>=1; }
  u64 sum=s[0]+s[1]+s[2];
  if(sum==q) return tab[s[0]*(q+1)+s[1]]>=D+2;
  int lev=__builtin_ctzll(sum/q*1ULL); // sum = q*2^lev
  u64 key=(s[0]<<34)|(s[1]<<6)|(u64)lev; // s[0] < 2^30, s[1] < 2^28*... adequate for sums < 2^29
  auto it=memo.find(key); int lo=0,hi=255;
  if(it!=memo.end()){ lo=it->second&255; hi=it->second>>8; if(D<=lo) return true; if(D>=hi) return false; }
  nodes++; if(nodes>maxnodes){ fprintf(stderr,"node limit\n"); exit(2); }
  u64 a=s[0],b=s[1],c=s[2];
  bool ok = safe(St{2*a,b-a,c},D-1) && safe(St{2*a,b,c-a},D-1) && safe(St{a,2*b,c-b},D-1);
  if(ok){ if(D>lo)lo=D; } else { if(D<hi)hi=D; }
  memo[key]=(uint16_t)(lo|(hi<<8));
  return ok; }
int main(int argc,char**argv){ q=atoll(argv[1]); int E=atoi(argv[2]); if(argc>3) maxnodes=atoll(argv[3]);
  Mq=0; while(5*(1ULL<<(Mq+1))<q) Mq++;
  // exact table for sum q
  tab.assign((q+1)*(q+1),255); long rem=0;
  for(u64 a=0;a<=q;a++)for(u64 b=0;a+b<=q;b++){ u64 c=q-a-b; if(a==0||b==0||c==0) tab[a*(q+1)+b]=0; else rem++; }
  int L=0; while(rem>0){ L++; long got=0;
    for(u64 a=1;a<q;a++)for(u64 b=1;a+b<q;b++){ if(tab[a*(q+1)+b]!=255)continue; u64 v[3]={a,b,q-a-b}; int ok=0;
      for(int i=0;i<3&&!ok;i++)for(int j=0;j<3&&!ok;j++){ if(i==j||v[i]>v[j])continue; u64 w[3]={v[0],v[1],v[2]}; w[j]-=w[i]; w[i]*=2; if(tab[w[0]*(q+1)+w[1]]==L-1)ok=1;}
      if(ok){tab[a*(q+1)+b]=254;got++;} }
    for(u64 a=1;a<q;a++)for(u64 b=1;a+b<q;b++) if(tab[a*(q+1)+b]==254)tab[a*(q+1)+b]=L;
    rem-=got; if(!got){fprintf(stderr,"stuck\n");return 1;} }
  int Dq=L; int I=Dq-Mq-2; // W_0^(i) nonempty only for i<=I
  if(I<0){ printf("q=%llu: D(q)=%d < M_q+2: conjecture violated at q?!\n",(unsigned long long)q,Dq); return 1; }
  vector<set<St>> W(I+2);
  for(u64 a=1;a<q;a++)for(u64 b=a;a+2*b<=q;b++){ int d=tab[a*(q+1)+b]; for(int i=0;i<=I;i++) if(d>=Mq+2+i) W[i].insert(St{a,b,q-a-b}); }
  printf("q=%llu M_q=%d D(q)=%d\n",(unsigned long long)q,Mq,Dq);
  for(int e=0;;e++){ u64 n=q<<e; int M=Mq+e; int inR=0; u64 U=1ULL<<M;
    if(!(n&1)) for(int k=2;k<=M-1;k+=4){ u64 m=n-(1ULL<<(M-k)); if(m%(1ULL<<(k+1))==0 && m<6*U) inR=1; }
    St ex{0,0,0}; if(!W[0].empty()) ex=*W[0].begin();
    printf("e=%d n=%llu M=%d residual=%d witnesses=%zu example=(%llu,%llu,%llu) sizes:",e,(unsigned long long)n,M,inR,W[0].size(),(unsigned long long)ex[0],(unsigned long long)ex[1],(unsigned long long)ex[2]);
    for(int i=0;i<=I;i++) printf(" %zu",W[i].size()); printf("  [search nodes so far %llu]\n",(unsigned long long)nodes); fflush(stdout);
    if(W[0].empty()){ printf("NO WITNESS at n=%llu : COUNTEREXAMPLE TO CONJECTURE 17\n",(unsigned long long)n); return 3; }
    if(e==E){ for(const St&w:W[0]) printf("W %llu %llu %llu\n",(unsigned long long)w[0],(unsigned long long)w[1],(unsigned long long)w[2]); break; }
    vector<set<St>> W2(I+2);
    for(int i=0;i<=I;i++){
      for(const St&w:W[i+1]){ W2[i].insert(St{2*w[0],2*w[1],2*w[2]}); }
      for(const St&w:W[i]) for(int pi=0;pi<3;pi++){ if(!(w[pi]&1)) continue; for(int ti=0;ti<3;ti++){ if(ti==pi) continue; int ri=3-pi-ti;
          St s; s[0]=w[pi]; s[1]=2*w[ti]+w[pi]; s[2]=2*w[ri]; srt(s);
          if(W2[i].count(s)) continue;
          if(safe(s,M+1+i)) W2[i].insert(s); } } }
    W.swap(W2); memo.clear(); }
  return 0; }
