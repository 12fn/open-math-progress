// exact values on all 3^C(n,2) positions (n<=6): 
// maxApp/maxMatch: max over orders+results of bad appearances / bad matches.  minimax adaptive likewise. Also hindsight restoration never stuck (n<=6).
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]);vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});int m=E.size();
 vector<long>p3(m+1,1);for(int i=1;i<=m;i++)p3[i]=3*p3[i-1];long N=p3[m];
 vector<int8_t>A(N),M(N),a(N),b(N);long stuck=0,states=0;
 // digit 0 unplayed,1 first wins,2 second wins. children have larger index
 for(long x=N-1;x>=0;x--){int s[8]={},r[8]={};int d[21];long y=x;for(int e=0;e<m;e++){d[e]=y%3;y/=3;auto[i,j]=E[e];if(!d[e]){r[i]++;r[j]++;}else s[d[e]==1?i:j]++;}
  bool iso[8];for(int i=0;i<n;i++){iso[i]=true;for(int j=0;j<n;j++)if(j!=i&&s[i]<=s[j]+r[j]&&s[j]<=s[i]+r[i])iso[i]=false;}
  int bA=0,bM=0,ba=99,bb=99;bool any=false;
  for(int e=0;e<m;e++)if(!d[e]){auto[i,j]=E[e];any=true;int k=iso[i]+iso[j],t=k>0;long u=x+p3[e],w=x+2*p3[e];
   bA=max(bA,k+max(A[u],A[w]));bM=max(bM,t+max(M[u],M[w]));ba=min(ba,k+max<int>(a[u],a[w]));bb=min(bb,t+max<int>(b[u],b[w]));}
  if(!any)ba=bb=0;A[x]=bA;M[x]=bM;a[x]=ba;b[x]=bb;
  // restoration: some played pair whose intervals meet after restoration
  bool played=false,ok=false;for(int e=0;e<m;e++)if(d[e]){played=true;auto[i,j]=E[e];int W=d[e]==1?i:j,L=i+j-W;int wl=s[W]-1,wh=s[W]+r[W],ll=s[L],lh=s[L]+r[L]+1;if(wl<=lh&&ll<=wh)ok=true;}
  if(played){states++;if(!ok)stuck++;}
 }
 printf("n=%d maxApp=%d maxMatch=%d (formula %d) adaptive minimax app=%d match=%d ; restoration stuck %ld of %ld states\n",n,A[0],M[0],n%2?n-5:n-4,a[0],b[0],stuck,states);
}
