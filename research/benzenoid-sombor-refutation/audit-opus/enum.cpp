// Redelmeier enumeration of fixed polyhexes; hole-free ones = benzenoids. Independent of the author's code.
// For each: s, b, e, N, runs f,g,c,k. Tests (4), (1), the 4a intermediate inequality and Delta>=7, exact minimisers of SO.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cmath>
#include <cstring>
using namespace std; typedef long long ll;
const int W=40; int dx[6]={1,0,-1,-1,0,1},dy[6]={0,1,1,0,-1,-1}; // cyclic at 60 deg
int off[6]; unsigned char occ[W*W],seen[W*W]; int H; int cells[32]; ll total[32],good[32];
int T(int j){int t=0;for(int i=1;i<=j;i++)t+=(i+5)/6;return t;} int Tt[200];
int C(int s){return (s*s+3)/12;}
struct Best{int b;ll cnt;int emin,emax;} best[32][80]; ll bad4=0,bad1=0,badD=0,badI=0,badrun=0,tight=0,ck=0; int minDelta=1<<30,minslack1=1<<30;
void test(int h){ total[h]++;
 int A=0,tri=0,b=0; int x0=99,x1=-1,y0=99,y1=-1,z0=199,z1=-1;
 for(int i=0;i<h;i++){int v=cells[i];int m=0;for(int d=0;d<6;d++)if(occ[v+off[d]])m|=1<<d;
  A+=__builtin_popcount(m); for(int d=0;d<6;d++){int p=m>>d&1,q=m>>((d+1)%6)&1,r=m>>((d+2)%6)&1; tri+=p&&q; b+=p&&!q&&r;}
  int x=v%W,y=v/W; x0=min(x0,x);x1=max(x1,x);y0=min(y0,y);y1=max(y1,y);z0=min(z0,x+y);z1=max(z1,x+y);}
 A/=2;tri/=3; if(h-A+tri!=1)return; good[h]++;
 int s=3*h-A, a=x1-x0+1,B=y1-y0+1,F=z1-z0+1,p=a+B+F,e=s-p; int N=0;
 for(int x=x0;x<=x1;x++)for(int y=y0;y<=y1;y++)if(x+y>=z0&&x+y<=z1)N++;
 if(tri!=2*h+1-s)badI++;
 // runs around missing cells
 int rc[7]={0}; for(int y=y0-1;y<=y1+1;y++)for(int x=x0-1;x<=x1+1;x++){int v=y*W+x;if(occ[v])continue;int m=0;for(int d=0;d<6;d++)if(occ[v+off[d]])m|=1<<d;
  if(!m)continue; if(m==63){badrun++;continue;} for(int d=0;d<6;d++)if((m>>d&1)&&!(m>>((d+5)%6)&1)){int l=0;while(m>>((d+l)%6)&1)l++;rc[l]++;}}
 int f=rc[2],g=rc[3],c=rc[4],k=rc[5],L=s-3; if(f+2*g+3*c+4*k!=L||g+2*c+3*k!=b)badrun++;
 int K=g+k,E=c+2*k,De=(2*L-E)*E+K*K-b*b+6*c+12*k; if(12*h>s*s+3-b*b-6*b-De&&true)badD++;
 if(c+k){ck++;minDelta=min(minDelta,De);}
 int sl=C(s)-h-Tt[b]; if(sl<0)bad4++; if(sl==0)tight++;
 int q=max(b-4*e,0); double r=N-h+e/2.0+e*e-Tt[q]; if(r<0)bad1++; 
 Best&t=best[h][s]; if(b>t.b){t={b,1,e,e};} else if(b==t.b){t.cnt++;t.emin=min(t.emin,e);t.emax=max(t.emax,e);} }
void rec(vector<int>&un,size_t i0,int n){ // standard Redelmeier
 while(un.size()>i0){int v=un.back();un.pop_back(); cells[n]=v;occ[v]=1;test(n+1);
  if(n+1<H){vector<int>nu(un);int added[6],na=0;for(int d=0;d<6;d++){int w=v+off[d];if(!seen[w]){seen[w]=1;added[na++]=w;nu.push_back(w);}}
   rec(nu,0,n+1);for(int j=0;j<na;j++)seen[added[j]]=0;} occ[v]=0;} }
int main(int ac,char**av){H=atoi(av[1]);for(int d=0;d<6;d++)off[d]=dy[d]*W+dx[d];for(int i=0;i<200;i++)Tt[i]=T(i);
 for(auto&r:best)for(auto&t:r)t.b=-1;
 int o=2*W+W/2; for(int i=0;i<W*W;i++)seen[i]=(i<o)||i%W==0||i%W==W-1; seen[o]=1; vector<int>un={o}; rec(un,0,0);
 double la=11+2*sqrt(26);
 for(int h=1;h<=H;h++){printf("h=%d fixed polyhexes %lld hole-free %lld\n",h,total[h],good[h]); if(h<2)continue;
  int S=0;while(S*S<12*h-3)S++; double bs=1e9;int bi=-1; 
  for(int s=1;s<80;s++)if(best[h][s].b>=0){double v=la*s-best[h][s].b;if(v<bs-1e-9){bs=v;bi=s;} int j=0;while(Tt[j+1]<=C(s)-h)j++; int cap=min(j,s-3);
    printf("  s=%d maxb=%d B=%d%s;",s,best[h][s].b,j,best[h][s].b==j?"*":"");}
  int j=0;while(Tt[j+1]<=C(S)-h)j++; printf("\n  minimiser s=%d (S=%d) b=%d formula %d, count %lld e in[%d,%d]\n",bi,S,best[h][bi].b,j,best[h][bi].cnt,best[h][bi].emin,best[h][bi].emax);
  if(bi!=S||best[h][bi].b!=j||best[h][bi].emax)printf("  MISMATCH\n");}
 printf("violations: (4) %lld, (1) %lld, 12h<=..-Delta %lld, ni %lld, runs %lld; equality in (4) %lld; systems with coves/fjords %lld min Delta %d\n",bad4,bad1,badD,badI,badrun,tight,ck,minDelta);}
