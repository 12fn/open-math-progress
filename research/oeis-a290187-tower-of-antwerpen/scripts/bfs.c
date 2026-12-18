// Exhaustive BFS for the A290187 puzzle on all 60^n positions.
// usage: bfs n arr.txt types.txt [threads]  -> prints matrix of set-to-set distances
// types.txt: one type per line:  name d p_1 .. p_d tail
//   p_1 = arrangement of the largest size, p_2 of the next, ...; the remaining n-d sizes:
//   tail 0: all = A0 (initial), 1: all = AG (goal), 2/3/4: each any of the 6 arrangements
//   with all three discs on rod 0/1/2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
static int MV[60][6], CONC[60], A0, AG, n; static uint64_t N, P60[12];
static const int PI[6]={0,0,1,1,2,2}, PJ[6]={1,2,0,2,0,1};
typedef struct { char name[64]; int d, p[12], tail; } type_t;
static type_t T[512]; static int nT; static int tw[3][6];
// enumerate states of a type, callback
static uint64_t *enum_type(const type_t *t, uint64_t *cnt){
    int free_ = n - t->d; if(free_<0){*cnt=0;return NULL;}
    uint64_t base=0; for(int q=0;q<t->d;q++) base += (uint64_t)t->p[q]*P60[n-1-q];
    uint64_t c=1; if(t->tail>=2) for(int s=0;s<free_;s++) c*=6;
    uint64_t *out=malloc(c*sizeof(uint64_t));
    for(uint64_t e=0;e<c;e++){ uint64_t v=base, r=e;
        for(int s=0;s<free_;s++){ int a; if(t->tail==0)a=A0; else if(t->tail==1)a=AG; else {a=tw[t->tail-2][r%6]; r/=6;} v+=(uint64_t)a*P60[s]; }
        out[e]=v; }
    *cnt=c; return out;
}
int main(int argc,char**argv){
    n=atoi(argv[1]); FILE*f=fopen(argv[2],"r"); int na; if(fscanf(f,"%d %d %d",&na,&A0,&AG)!=3) return 1;
    int c3[3]={0,0,0};
    for(int a=0;a<60;a++){ for(int p=0;p<6;p++) if(fscanf(f,"%d",&MV[a][p])!=1) return 1; if(fscanf(f,"%d",&CONC[a])!=1) return 1; if(CONC[a]>=0) tw[CONC[a]][c3[CONC[a]]++]=a; }
    fclose(f);
    f=fopen(argv[3],"r"); nT=0;
    while(fscanf(f,"%63s %d",T[nT].name,&T[nT].d)==2){ for(int q=0;q<T[nT].d;q++) if(fscanf(f,"%d",&T[nT].p[q])!=1) return 1; if(fscanf(f,"%d",&T[nT].tail)!=1) return 1; nT++; }
    fclose(f);
    int th = argc>4?atoi(argv[4]):4; omp_set_num_threads(th);
    P60[0]=1; for(int i=1;i<12;i++) P60[i]=P60[i-1]*60; N=P60[n];
    int *res=malloc(sizeof(int)*nT*nT);
    #pragma omp parallel for schedule(dynamic,1)
    for(int src=0;src<nT;src++){
        uint16_t *dist=malloc(N*2); memset(dist,0xff,N*2);
        uint32_t *q=malloc(N*4); uint64_t qh=0,qt=0,cnt;
        uint64_t *S=enum_type(&T[src],&cnt);
        for(uint64_t e=0;e<cnt;e++) if(dist[S[e]]==0xffff){dist[S[e]]=0;q[qt++]=(uint32_t)S[e];}
        free(S);
        while(qh<qt){ uint64_t v=q[qh++]; int dv=dist[v]; uint64_t r=v; int k=-1;
            for(int s=0;s<n;s++){ int a=r%60; r/=60;
                for(int p=0;p<6;p++){ if(k>=0&&(PI[p]==k||PJ[p]==k)) continue; int b=MV[a][p]; if(b<0) continue;
                    uint64_t w=v+(int64_t)(b-a)*(int64_t)P60[s]; if(dist[w]==0xffff){dist[w]=dv+1;q[qt++]=(uint32_t)w;} }
                int c=CONC[a]; if(c<0||(k>=0&&c!=k)) break; k=c; }
        }
        if(qt!=N) fprintf(stderr,"src %d: reached %llu of %llu\n",src,(unsigned long long)qt,(unsigned long long)N);
        int ecc=dist[q[qt-1]];
        for(int t=0;t<nT;t++){ uint64_t c2; uint64_t *E=enum_type(&T[t],&c2); int m=0xffff; for(uint64_t e=0;e<c2;e++) if(dist[E[e]]<m) m=dist[E[e]]; free(E); res[src*nT+t]=m; }
        fprintf(stderr,"n=%d src=%s done ecc=%d reached=%llu\n",n,T[src].name,ecc,(unsigned long long)qt);
        free(dist); free(q);
    }
    printf("%d %d\n",n,nT);
    for(int s=0;s<nT;s++){ printf("%s",T[s].name); for(int t=0;t<nT;t++) printf(" %d",res[s*nT+t]); printf("\n"); }
    return 0;
}
