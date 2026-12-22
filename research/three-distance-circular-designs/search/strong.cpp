#include <cstdio>
#include <random>
using namespace std;
const int n=27;
int plusv[n][n],z[n][n],m[n][n],L[n],R[n],u[n],v[n],s[n*n];
mt19937 gen(42);
void lin(int *a,int size){
 int r=gen()%size,t=gen()%size,h=gen()%size;
 for(int i=0;i<n;i++){
 a[i]=0;
 for(int j=i%3;j--; )a[i]=plusv[a[i]][r];
 for(int j=i/3%3;j--; )a[i]=plusv[a[i]][t];
 for(int j=i/9;j--; )a[i]=plusv[a[i]][h];
 }
}
int main(){
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)
 for(int i:{1,3,9})plusv[x][y]+=i*((x/i+y/i)%3);
 for(int t=1;;t++){
 lin(L,n);lin(R,n);lin(u,3);lin(v,3);
 int r=gen()%n,h=gen()%n;if(!r)continue;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)
 z[i][j]=plusv[plusv[L[i]][R[j]]][(u[i]+v[j])%3?h:plusv[h][r]];
 for(int i=0;i<n;i++){
 int a=0,b=0,c=0;
 for(int j=0;j<n;j++){
 int x=1<<z[i][j],y=1<<z[j][i],w=1<<z[j][z[i][j]];
 if(a&x||b&y||c&w)goto fail;
 a|=x;b|=y;c|=w;
 }
 }
 {int i=0,j=0;
 for(int k=0;k<n*n;k++){
 s[k]=i;
 int x=z[i][j];i=j;j=x;if(!i&&!j&&k<n*n-1)goto fail;
 }
 for(int x:s)printf("%d ",x);puts("");
 fprintf(stderr,"%d trials\n",t);return 0;}
 fail:;
 }
}
