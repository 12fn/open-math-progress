// Candidate A: simple permutations in Av(2341,25314,42513,42531,45213,45231,52314,642135,642153)
// (permutations sortable by two pop stacks in parallel with bypass; Cioni-Ferrari-Smith arXiv:2503.08285 Prop 8.2)
// Conjecture: #simples a_n = F_{2n-5}-1 (n odd>=3), F_{2n-5} (n even>3).
// Class enumerated by inserting a new maximum (class is closed under deleting the max).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NP 9
static const char *PS[NP]={"2341","25314","42513","42531","45213","45231","52314","642135","642153"};
static int pl[NP], pat[NP][8];
static int PRINT=0; static FILE*OUT; static int N; static long long cnt[20], simp[20];
static int p[20];
// does p[0..n) contain pattern q (len k) using position m (of max)? backtracking
static int k_, *q_, n_, mpos, qmax;
static int ch[8];
static int rec(int i,int start){
  if(i==k_) return 1;
  // positions strictly increasing; pattern index qmax must map to mpos
  int lo=start, hi=n_-(k_-i);
  if(i==qmax){ if(mpos<start||mpos>hi) return 0; lo=hi=mpos; }
  else if(i<qmax){ if(hi>mpos-(qmax-i)) hi=mpos-(qmax-i); }
  for(int j=lo;j<=hi;j++){
    int ok=1;
    for(int t=0;t<i&&ok;t++){ if((q_[t]<q_[i])!=(p[ch[t]]<p[j])) ok=0; }
    if(!ok) continue;
    ch[i]=j; if(rec(i+1,j+1)) return 1;
  }
  return 0;
}
static int bad(int n,int m){
  for(int a=0;a<NP;a++){ if(pl[a]>n) continue; k_=pl[a]; q_=pat[a]; n_=n; mpos=m;
    for(int i=0;i<k_;i++) if(q_[i]==k_) qmax=i;
    if(rec(0,0)) return 1; }
  return 0;
}
static int simple(int n){
  if(n<=2) return 1;
  for(int i=0;i<n;i++){ int mn=p[i],mx=p[i];
    for(int j=i+1;j<n;j++){ if(p[j]<mn)mn=p[j]; if(p[j]>mx)mx=p[j];
      if(j-i+1<n && mx-mn==j-i) return 0; } }
  return 1;
}
static void go(int n){
  cnt[n]++; if(simple(n)){ simp[n]++; if(PRINT){ for(int i=0;i<n;i++) fprintf(OUT,"%d%c",p[i],i==n-1?10:32);} }
  if(n==N) return;
  // insert n+1 at position m
  for(int m=n;m>=0;m--){
    for(int j=n;j>m;j--) p[j]=p[j-1];
    p[m]=n+1;
    if(!bad(n+1,m)) go(n+1);
    for(int j=m;j<n;j++) p[j]=p[j+1];
  }
}
int main(int argc,char**argv){
  N=argc>1?atoi(argv[1]):10; if(argc>2){PRINT=1; OUT=fopen(argv[2],"w");}
  for(int a=0;a<NP;a++){ pl[a]=strlen(PS[a]); for(int i=0;i<pl[a];i++) pat[a][i]=PS[a][i]-'0'; }
  p[0]=1; go(1);
  long long F[60]; F[0]=0;F[1]=1; for(int i=2;i<60;i++)F[i]=F[i-1]+F[i-2];
  for(int n=1;n<=N;n++){ long long c = n>=3 ? ((n%2)?F[2*n-5]-1:F[2*n-5]) : (n==2?2:1);
    printf("n=%d class=%lld simples=%lld conj=%lld %s\n",n,cnt[n],simp[n],c,simp[n]==c?"OK":"MISMATCH"); }
}
