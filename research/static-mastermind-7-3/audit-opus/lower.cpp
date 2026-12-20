// Independent exclusion of 4 questions for static Mastermind n=7,k=3.
// Proves the STRONGER statement: for every 4x7 question matrix, the map
// x -> (4 black counts, colour histogram of x) is non-injective on {0,1,2}^7.
// (B,W) answers are a function of this, so 4 questions never suffice.
// Method: orderly DFS over sorted MULTISETS of columns (repeats allowed; no use
// of the distinct-column lemma), pruning by heredity (collision on subset
// extends) and by lex-min canonicity under S4(rows) x S3(colours).
#include <bits/stdc++.h>
using namespace std;
int dig[81][4];
int G[144][81];
int ng=0;
static unsigned stampv=0; static vector<unsigned> stamp(1<<18,0);
int cols[8];
long long nodes[8], good[8];
bool isGood(int k){
  // enumerate 3^k words
  int tot=1; for(int i=0;i<k;i++) tot*=3;
  stampv++;
  int x[8];
  for(int w=0;w<tot;w++){
    int t=w; int h[3]={0,0,0}; int b[4]={0,0,0,0};
    for(int i=0;i<k;i++){ x[i]=t%3; t/=3; h[x[i]]++; for(int r=0;r<4;r++) b[r]+= (dig[cols[i]][r]==x[i]); }
    unsigned key=b[0]|(b[1]<<3)|(b[2]<<6)|(b[3]<<9)|(h[0]<<12)|(h[1]<<15);
    if(stamp[key]==stampv) return false;
    stamp[key]=stampv;
  }
  return true;
}
bool isCanon(int k){
  int img[8];
  for(int g=1;g<ng;g++){
    for(int i=0;i<k;i++) img[i]=G[g][cols[i]];
    sort(img,img+k);
    for(int i=0;i<k;i++){ if(img[i]<cols[i]) return false; if(img[i]>cols[i]) break; }
  }
  return true;
}
long long survivors7=0;
void dfs(int k){ // k columns chosen
  if(k==7){ survivors7++; fprintf(stderr,"SURVIVOR"); for(int i=0;i<7;i++) fprintf(stderr," %d",cols[i]); fprintf(stderr,"\n"); return; }
  int lo = k? cols[k-1]:0;
  for(int c=lo;c<81;c++){
    cols[k]=c; nodes[k+1]++;
    if(!isCanon(k+1)) continue;
    if(!isGood(k+1)) continue;
    good[k+1]++;
    dfs(k+1);
  }
}
int main(){
  for(int c=0;c<81;c++){int t=c; for(int r=0;r<4;r++){dig[c][r]=t%3;t/=3;}}
  int rp[4]={0,1,2,3};
  do{ int f[3]={0,1,2};
    do{ for(int c=0;c<81;c++){ int v=0,p=1; for(int j=0;j<4;j++){ v+=f[dig[c][rp[j]]]*p; p*=3;} G[ng][c]=v; }
        ng++; } while(next_permutation(f,f+3));
  } while(next_permutation(rp,rp+4));
  // ensure G[0] is identity
  for(int c=0;c<81;c++) assert(G[0][c]==c);
  assert(ng==144);
  dfs(0);
  for(int k=1;k<=7;k++) printf("k=%d tried=%lld canonical_good=%lld\n",k,nodes[k],good[k]);
  printf("survivors at k=7: %lld\n",survivors7);
  // sanity: the 5-row witness restricted? Also check a known good size-6? print counts only.
}
