/* Shared helpers for the audit: permutations and Gale-Shapley. Written independently. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 6
static int NP; static int PERM[720][MAXN]; /* PERM[k][r] = person at rank r */
static int RANKOF[720][MAXN];               /* RANKOF[k][x] = rank of person x */
static void gen_perms(int n){
  int a[MAXN]; for(int i=0;i<n;i++)a[i]=i; NP=0;
  /* lexicographic next_permutation */
  for(;;){
    for(int i=0;i<n;i++){PERM[NP][i]=a[i]; RANKOF[NP][a[i]]=i;} NP++;
    int i=n-2; while(i>=0&&a[i]>a[i+1])i--; if(i<0)break;
    int j=n-1; while(a[j]<a[i])j--; int t=a[i];a[i]=a[j];a[j]=t;
    for(int l=i+1,r=n-1;l<r;l++,r--){t=a[l];a[l]=a[r];a[r]=t;}
  }
}
/* proposer-optimal matching. pp[i] = perm index of proposer i's list, rr[j] = perm index of receiver j's list.
   out[i] = receiver matched to proposer i. */
static inline void gs(int n,const int*pp,const int*rr,int*out){
  int next[MAXN]={0}, holder[MAXN]; int freeq[MAXN], nf=0;
  for(int j=0;j<n;j++)holder[j]=-1;
  for(int i=0;i<n;i++)freeq[nf++]=i;
  while(nf){
    int i=freeq[--nf];
    int j=PERM[pp[i]][next[i]++];
    int h=holder[j];
    if(h<0){holder[j]=i;}
    else if(RANKOF[rr[j]][i]<RANKOF[rr[j]][h]){holder[j]=i;freeq[nf++]=h;}
    else freeq[nf++]=i;
  }
  for(int j=0;j<n;j++)out[holder[j]]=j;
}
