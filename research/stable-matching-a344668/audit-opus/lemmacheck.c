/* Per-profile test of proof.md Sec.2 lemma at n=5 on random profiles: relative to the man-optimal
   stable matching mu, "both pointer graphs acyclic" must coincide with "M-opt == W-opt".
   Also counts the number of stable matchings by brute force over all 120 matchings. Usage: lemmacheck n N seed */
#include "common.h"
static uint64_t x;
static inline uint64_t nxt(void){uint64_t z=(x+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);}
static int n;
static int stable(const int*m,const int*w,const int*p){ int pinv[MAXN]; for(int i=0;i<n;i++)pinv[p[i]]=i;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(RANKOF[m[i]][j]<RANKOF[m[i]][p[i]] && RANKOF[w[j]][i]<RANKOF[w[j]][pinv[j]])return 0; return 1;}
static int hascycle(const int*nx){ for(int v=0;v<n;v++){int u=v,s=0; while(u>=0&&s<=n){u=nx[u];s++;} if(u>=0) return 1;} return 0;}
int main(int argc,char**argv){ n=atoi(argv[1]); long long N=atoll(argv[2]); x=strtoull(argv[3],0,10); gen_perms(n);
  long long bad=0, uniq=0;
  for(long long t=0;t<N;t++){ int m[MAXN],w[MAXN],a[MAXN],b[MAXN],ainv[MAXN];
    for(int i=0;i<n;i++) m[i]=nxt()%NP; for(int j=0;j<n;j++) w[j]=nxt()%NP;
    gs(n,m,w,a); gs(n,w,m,b); for(int i=0;i<n;i++)ainv[a[i]]=i;
    int eq=1; for(int i=0;i<n;i++) if(b[a[i]]!=i) eq=0;
    int cnt=0; for(int k=0;k<NP;k++) cnt+=stable(m,w,PERM[k]);
    /* pointer graphs on man labels: man i -> man whose partner is i's favourite willing woman */
    int pm[MAXN], pw[MAXN];
    for(int i=0;i<n;i++){ pm[i]=-1; for(int r=0;r<n;r++){int j=PERM[m[i]][r]; if(j==a[i])continue;
        if(RANKOF[w[j]][i]<RANKOF[w[j]][ainv[j]]){pm[i]=ainv[j];break;}}}
    for(int j=0;j<n;j++){ pw[ainv[j]]=-1; for(int r=0;r<n;r++){int i=PERM[w[j]][r]; if(i==ainv[j])continue;
        if(RANKOF[m[i]][j]<RANKOF[m[i]][a[i]]){pw[ainv[j]]=i;break;}}}
    int lem = !hascycle(pm) && !hascycle(pw);
    if(lem!=eq || eq!=(cnt==1)) bad++;
    uniq+=eq; }
  printf("n=%d N=%lld unique=%lld disagreements=%lld\n",n,N,uniq,bad); return 0; }
