// evd.c -- independent exhaustive solver for extended irregular domination of paths (Mella-Pasotti Def. 1.1).
// Question answered: does P_n (vertices 0..n-1) admit a labelling of AT MOST k vertices, one label per vertex,
// labels pairwise distinct non-negative integers, such that every vertex w has a labelled v with |v-w| = label(v)
// (label 0 covers only itself)?  Label 0 is optional (mode A) or mandatory (mode Z, argv[3]="z") or forbidden
// (mode I, argv[3]="i", = irregular domination gamma_i).
// Labels >= n cover nothing and can be dropped, so labels are taken from 0..n-1.
// Method: "cap-2" labels l with 2l <= n-1 are decided first, in decreasing order (unused, or placed at a free vertex).
// Then the "cap-1" labels (0 and l with 2l > n-1; each covers at most one vertex) are chosen by branching on the
// lowest uncovered vertex.  Prune: uncovered <= sum of the R largest capacities still available (R = k - used).
// Reflection symmetry is NOT broken (keeps the program simple).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, k, mode; // mode 0: 0 optional, 1: 0 mandatory, 2: 0 forbidden
static int lab[256], cov[256], usedl[256];
static long long nodes = 0; static int found = 0; static int sol[256];
static int H; // largest cap-2 label = (n-1)/2
static int ncap1_free(void){ int c=0; for(int l=0;l<n;l++) if(!usedl[l] && (l==0 || 2*l>n-1)){ if(l==0 && mode==2) continue; c++; } return c; }
static int uncovered(void){ int u=0; for(int i=0;i<n;i++) if(!cov[i]) u++; return u; }
static void cover(int p,int l,int d){ if(l==0) cov[p]+=d; else { if(p-l>=0) cov[p-l]+=d; if(p+l<n) cov[p+l]+=d; } }
static void phase2(int used){
  if(found) return; nodes++;
  int w=-1,U=0; for(int i=0;i<n;i++) if(!cov[i]){ if(w<0) w=i; U++; }
  if(w<0){ if(mode==1 && !usedl[0]) { /* need a 0: place it anywhere free if budget allows */
             if(used<k) for(int p=0;p<n;p++) if(lab[p]<0){ lab[p]=0; usedl[0]=1; found=1; memcpy(sol,lab,sizeof(int)*n); lab[p]=-1; usedl[0]=0; return; }
             return; }
           found=1; memcpy(sol,lab,sizeof(int)*n); return; }
  int R=k-used; if(R<=0) return;
  int c1=ncap1_free(); if((R<c1?R:c1) < U) return;
  if(mode==1 && !usedl[0] && R<=U-1+1 && 0){ }
  for(int l=0;l<n;l++){ if(usedl[l]) continue; if(!(l==0 || 2*l>n-1)) continue; if(l==0 && mode==2) continue;
    int ps[2],np=0; if(l==0) ps[np++]=w; else { if(w+l<n) ps[np++]=w+l; if(w-l>=0) ps[np++]=w-l; }
    for(int a=0;a<np;a++){ int p=ps[a]; if(lab[p]>=0) continue;
      lab[p]=l; usedl[l]=1; cover(p,l,1); phase2(used+1); cover(p,l,-1); usedl[l]=0; lab[p]=-1; if(found) return; }
  }
}
static void phase1(int l,int used){ // deciding cap-2 label l (l = H..1)
  if(found) return; nodes++;
  int U=uncovered(); int R=k-used; if(R<0) return;
  int a = R<l?R:l; int c1=ncap1_free(); int rest=R-a; int best=2*a + (rest<c1?rest:c1);
  if(best<U) return;
  if(l==0){ phase2(used); return; }
  for(int p=0;p<n;p++) if(lab[p]<0){
    if(p-l<0 && p+l>=n) continue;
    lab[p]=l; usedl[l]=1; cover(p,l,1); phase1(l-1,used+1); cover(p,l,-1); usedl[l]=0; lab[p]=-1; if(found) return; }
  phase1(l-1,used);
}
int main(int argc,char**argv){
  n=atoi(argv[1]); k=atoi(argv[2]); mode=0; if(argc>3){ if(argv[3][0]=='z') mode=1; else if(argv[3][0]=='i') mode=2; }
  H=(n-1)/2; for(int i=0;i<n;i++){ lab[i]=-1; cov[i]=0; usedl[i]=0; }
  phase1(H,0);
  printf("evd n=%d k=%d mode=%s: %s nodes=%lld\n",n,k,mode==0?"0-optional":mode==1?"0-mandatory":"no-0",found?"EXISTS":"NONE",nodes);
  if(found){ // independent re-verification
    int cnt=0, ok=1, seen[256]={0}; for(int i=0;i<n;i++) if(sol[i]>=0){ cnt++; if(seen[sol[i]]) ok=0; seen[sol[i]]=1; }
    for(int w=0;w<n;w++){ int c=0; for(int v=0;v<n;v++) if(sol[v]>=0 && abs(v-w)==sol[v]) c=1; if(!c) ok=0; }
    if(cnt>k) ok=0; if(mode==1 && !seen[0]) ok=0; if(mode==2 && seen[0]) ok=0;
    printf("labels=%d verified=%s\n[",cnt,ok?"yes":"NO"); for(int i=0;i<n;i++){ if(sol[i]>=0) printf("%d",sol[i]); else printf("_"); printf(i<n-1?", ":"]\n"); } }
  return 0;
}
