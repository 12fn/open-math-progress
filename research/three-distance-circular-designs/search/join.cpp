#include <cstdio>
#include <random>
using namespace std;
const int q=27,N=q*q;
int add[N][N],form[4][N],f[N],image[N],seen[6][N];
mt19937 rng(43);
void lin(int *a,int size){
 a[0]=0;
 for(int i=1;i<N;i*=3){
 int c=rng()%size;
 for(int j=i;j<3*i;j++)a[j]=add[a[j-i]][c];
 }
}
int main(){
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)for(int i=1;i<N;i*=3)add[x][y]+=i*((x/i+y/i)%3);
 for(int i=0;i<N;i++){
 int x=i%q,y=i/q;
 form[0][i]=x;form[1][i]=add[x][y];form[2][i]=add[x][add[y][y]];
 // fourth form x+Ay, A multiplication by T in F3[T]/(T^3-T-1)
 int Ay=add[(y*3)%27][4*(y/9)];
 form[3][i]=add[x][Ay];
 }
 for(int t=1;;t++){
 lin(f,3);lin(image,N);
 int a=rng()%N,b=rng()%N;
 for(int i=0;i<N;i++)image[i]=add[image[i]][f[i]?a:b];
 int j=0;
 for(int i=0;i<N;i++){
 int z=image[j];int k=0;
 for(int r=0;r<3;r++)for(int l=r;l<3;l++){
 int &s=seen[k++][form[l][j]*q+form[r][z]];
 if(s==t)goto fail;
 s=t;
 }
 j=z;if(j==0&&i<N-1)goto fail;
 }
 if(j)goto fail;
 fprintf(stderr,"%d trials\n",t);
 for(int x:image)printf("%d ",x);puts("");return 0;
 fail:;
 }
}
