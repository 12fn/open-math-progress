/* Auditor's independent genome sampler.
 * literal mode:  gsim L n samples model seed   (model 0 = uniform matching, 1 = one circular chromosome)
 *   builds the actual adjacency matching A on 2n extremities and the single-circle reference B,
 *   traverses the alternating cycles of A u B, outputs per sample the 12 counts of cycles by
 *   half-length mod 12 (enough for q in {1,2,3,4,6,12}).
 * feller mode:   gsim F n samples seed
 *   exact Ewens(1/2) cycle type via the Feller coupling with geometric skipping (n up to ~1e18).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t S[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t r=rotl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rotl(S[3],45);return r;}
static inline uint64_t below(uint64_t n){ /* unbiased */ uint64_t x,l=(-n)%n; do x=nxt(); while(x<l); return x%n;}
static inline long double unif(void){return ((nxt()>>11)+0.5L)*(1.0L/9007199254740992.0L);}
static void seed(uint64_t s){for(int i=0;i<4;i++){s+=0x9E3779B97F4A7C15ULL;uint64_t z=s;z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;S[i]=z^(z>>31);}}

/* lgr(x) = lnGamma(x+1/2) - lnGamma(x), x>=1, accurate for huge x */
static long double lgr(long double x){
    if (x < 1e4L) return lgammal(x+0.5L)-lgammal(x);
    long double t=1.0L/x; /* asymptotic: th*ln x + th(th-1)/(2x) + ... for th=1/2 */
    return 0.5L*logl(x) - t/8.0L + t*t*t/192.0L ;
}

int main(int argc,char**argv){
    if(argv[1][0]=='L'){
        long n=atol(argv[2]); int ns=atoi(argv[3]); int model=atoi(argv[4]); seed(atoll(argv[5]));
        long V=2*n; long *A=malloc(V*sizeof(long)), *Bm=malloc(V*sizeof(long)), *p=malloc(V*sizeof(long));
        char *vis=malloc(V);
        for(long i=0;i<n;i++){ long hd=2*i+1, tl=2*((i+1)%n); Bm[hd]=tl; Bm[tl]=hd; }
        for(int sm=0;sm<ns;sm++){
            if(model==0){
                for(long i=0;i<V;i++)p[i]=i;
                for(long i=V-1;i>0;i--){long j=below(i+1);long t=p[i];p[i]=p[j];p[j]=t;}
                for(long i=0;i<V;i+=2){A[p[i]]=p[i+1];A[p[i+1]]=p[i];}
            } else {
                for(long i=0;i<n;i++)p[i]=i;
                for(long i=n-1;i>0;i--){long j=below(i+1);long t=p[i];p[i]=p[j];p[j]=t;}
                /* signs; right end of gene g: head if +, tail if -; left end opposite */
                long *R=p+n; /* reuse storage for ends: R[j]=right end, need left end too */
                static long *Lf=0; if(!Lf) Lf=malloc(n*sizeof(long));
                for(long j=0;j<n;j++){ int sg=nxt()&1; long g=p[j]; R[j]= sg? 2*g+1:2*g; Lf[j]= sg? 2*g:2*g+1; }
                for(long j=0;j<n;j++){ long a=R[j], b=Lf[(j+1)%n]; A[a]=b; A[b]=a; }
            }
            long cnt[12]={0};
            for(long i=0;i<V;i++)vis[i]=0;
            for(long s=0;s<V;s++){ if(vis[s])continue; long v=s,len=0;
                do{ vis[v]=1; long w=A[v]; vis[w]=1; len++; v=Bm[w]; }while(v!=s);
                cnt[len%12]++; }
            for(int r=0;r<12;r++)printf("%ld%c",cnt[r],r==11?'\n':' ');
        }
    } else {
        /* Feller coupling: xi_i ~ Bern(th/(th+i-1)), i=1..n, xi_1=1, xi_{n+1}=1 appended.
           cycle lengths = gaps between consecutive ones. P(no success in i+1..j)=G(j)G(th+i)/(G(i)G(th+j)). */
        long double n=strtold(argv[2],0); int ns=atoi(argv[3]); seed(atoll(argv[4]));
        uint64_t N=(uint64_t)n;
        for(int sm=0;sm<ns;sm++){
            long cnt[12]={0}; uint64_t i=1;
            for(;;){
                long double lu=logl(unif()); long double base=lgr((long double)i);
                /* logS(j)=lgr(i)-lgr(j); find smallest j>i with logS(j)<lu, else none <=N */
                if (base-lgr((long double)N) >= lu){ cnt[(N+1-i)%12]++; break; }
                uint64_t lo=i, hi=N; /* logS(lo)>=lu (logS(i)=0), logS(hi)<lu */
                while(hi-lo>1){ uint64_t mid=lo+(hi-lo)/2; if(base-lgr((long double)mid)>=lu) lo=mid; else hi=mid; }
                cnt[(hi-i)%12]++; i=hi;
            }
            for(int r=0;r<12;r++)printf("%ld%c",cnt[r],r==11?'\n':' ');
        }
    }
    return 0;
}
