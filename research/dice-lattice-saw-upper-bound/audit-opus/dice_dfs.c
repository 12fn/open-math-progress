/* Independent dice-lattice SAW counter. Nodes: hubs (x,y) and faces (x,y,U/D).
   U(x,y) = {(x,y),(x+1,y),(x,y+1)}, D(x,y) = {(x+1,y),(x,y+1),(x+1,y+1)} in 60-deg basis. */
#include <stdio.h>
#include <stdlib.h>
#define N 64
#define OFF 32
static unsigned char hub[N][N], face[N][N][2];
static long long cnt[40]; static int NMAX;
static void dfs_face(int x,int y,int t,int n);
static void dfs_hub(int x,int y,int n){
  cnt[n]++; if(n==NMAX) return;
  hub[x][y]=1;
  /* faces containing hub (x,y): U(x,y),U(x-1,y),U(x,y-1), D(x-1,y),D(x,y-1),D(x-1,y-1) */
  int fx[6]={x,x-1,x,x-1,x,x-1}, fy[6]={y,y,y-1,y,y-1,y-1}, ft[6]={0,0,0,1,1,1};
  for(int k=0;k<6;k++) if(!face[fx[k]][fy[k]][ft[k]]) dfs_face(fx[k],fy[k],ft[k],n+1);
  hub[x][y]=0;
}
static void dfs_face(int x,int y,int t,int n){
  cnt[n]++; if(n==NMAX) return;
  face[x][y][t]=1;
  int hx[3],hy[3];
  if(t==0){hx[0]=x;hy[0]=y;hx[1]=x+1;hy[1]=y;hx[2]=x;hy[2]=y+1;}
  else {hx[0]=x+1;hy[0]=y;hx[1]=x;hy[1]=y+1;hx[2]=x+1;hy[2]=y+1;}
  for(int k=0;k<3;k++) if(!hub[hx[k]][hy[k]]) dfs_hub(hx[k],hy[k],n+1);
  face[x][y][t]=0;
}
int main(int c,char**v){ NMAX=atoi(v[1]); int type=atoi(v[2]);
  if(type==0) dfs_hub(OFF,OFF,0); else dfs_face(OFF,OFF,type-1,0);
  for(int n=0;n<=NMAX;n++) printf("%d %lld\n",n,cnt[n]); return 0;}
