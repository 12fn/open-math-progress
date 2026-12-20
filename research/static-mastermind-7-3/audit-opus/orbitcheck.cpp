// Validate canonical pruning: for k<=5, count all good sorted multisets directly (no symmetry)
// and compare against sum of orbit sizes of the canonical good ones.
#include <bits/stdc++.h>
using namespace std;
int dig[81][4]; int G[144][81]; int ng=0;
unsigned stampv=0; vector<unsigned> stamp(1<<18,0);
int cols[8];
bool isGood(int k){ int tot=1; for(int i=0;i<k;i++) tot*=3; stampv++;
  for(int w=0;w<tot;w++){ int t=w,h[3]={0,0,0},b[4]={0,0,0,0};
    for(int i=0;i<k;i++){int x=t%3;t/=3;h[x]++;for(int r=0;r<4;r++) b[r]+=(dig[cols[i]][r]==x);}
    unsigned key=b[0]|(b[1]<<3)|(b[2]<<6)|(b[3]<<9)|(h[0]<<12)|(h[1]<<15);
    if(stamp[key]==stampv) return false; stamp[key]=stampv;} return true;}
const int K=5; long long all[K+1], orb[K+1];
bool canon(int k,long long &osz){ set<vector<int>> imgs; vector<int> me(cols,cols+k); bool c=true;
  for(int g=0;g<ng;g++){ vector<int> v(k); for(int i=0;i<k;i++) v[i]=G[g][cols[i]]; sort(v.begin(),v.end()); if(v<me) c=false; imgs.insert(v);} osz=imgs.size(); return c;}
void dfs(int k){ if(k==K) return; int lo=k?cols[k-1]:0;
  for(int c=lo;c<81;c++){ cols[k]=c; if(!isGood(k+1)) continue; all[k+1]++; long long o; if(canon(k+1,o)) orb[k+1]+=o; dfs(k+1);} }
int main(){ for(int c=0;c<81;c++){int t=c;for(int r=0;r<4;r++){dig[c][r]=t%3;t/=3;}}
 int rp[4]={0,1,2,3}; do{int f[3]={0,1,2}; do{for(int c=0;c<81;c++){int v=0,p=1;for(int j=0;j<4;j++){v+=f[dig[c][rp[j]]]*p;p*=3;}G[ng][c]=v;}ng++;}while(next_permutation(f,f+3));}while(next_permutation(rp,rp+4));
 dfs(0); for(int k=1;k<=K;k++) printf("k=%d all_good=%lld sum_orbits_of_canonical=%lld %s\n",k,all[k],orb[k],all[k]==orb[k]?"OK":"MISMATCH");}
