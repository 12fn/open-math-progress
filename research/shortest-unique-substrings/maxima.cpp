// Exact maximum number of point SUSs over all words of length n with exactly SIG letters (up to renaming).
// g++ -O3 -o maxima maxima.cpp && ./maxima SIG NMAX     (./maxima 2 26 takes about 15 seconds)
#include <cstdio>
#include <cstdlib>
#include <cstring>
int n,sig,best; long long num; unsigned char s[40],bs[40]; int l[40][41]; int mx[40][40];
// letters are chosen from the right end; l[i][j] = common prefix of suffixes i<j; mx[i][.] = longest repeat from each start, seen so far
static void rec(int i,int k){
  if(i<0){ if(k!=sig) return; const int*m=mx[0]; int lam[40]; memset(lam,99,sizeof lam); int need[41]; need[n]=1000;
    for(int a=n-1;a>=0;a--){int e=m[a]+1; need[a]=a+e<=n?e:1000;}
    int ml[40],mr[40],c=0; for(int a=0;a<n;a++) if(need[a]<1000&&(a+1>=n||need[a+1]>=need[a])){ml[c]=a;mr[c]=a+need[a]-1;c++;for(int p=a;p<a+need[a];p++)if(lam[p]>need[a])lam[p]=need[a];}
    for(int p=1;p<n;p++)if(lam[p]>lam[p-1]+1)lam[p]=lam[p-1]+1;
    for(int p=n-2;p>=0;p--)if(lam[p]>lam[p+1]+1)lam[p]=lam[p+1]+1;
    int r=0; for(int p=0;p+1<n;p++) r+=lam[p]!=lam[p+1];
    for(int q=0;q<c;q++){int L=mr[q]-ml[q]+1; for(int p=ml[q];p<=mr[q];p++) if(lam[p]==L){r++;break;}}
    if(r>best){best=r;num=0;memcpy(bs,s,40);} if(r==best)num++; return; }
  if(k+i+1<sig) return;
  for(int a=0;a<=k&&a<sig;a++){ s[i]=a; int M=0; for(int j=i+1;j<n;j++){ int v=s[j]==a?(j+1<n?l[i+1][j+1]:0)+1:0; l[i][j]=v; int o=mx[i+1][j]; mx[i][j]=v>o?v:o; if(v>M)M=v; } mx[i][i]=M; rec(i-1,a==k?k+1:k); }
}
int main(int c,char**v){ sig=atoi(v[1]); for(n=2;n<=atoi(v[2]);n++){ best=0; num=0; memset(mx,0,sizeof mx); memset(l,0,sizeof l); if(n<sig)continue; rec(n-1,0);
  printf("letters %d n %d max %d conjectured %d words %lld e.g. ",sig,n,best,n+sig-2,num); for(int i=0;i<n;i++)putchar('a'+bs[i]); puts(""); fflush(stdout);} }
