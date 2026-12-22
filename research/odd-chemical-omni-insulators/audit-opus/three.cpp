// AUDIT: degree-three bound by a different reduction. Input: nauty "multig -T" cubic multigraphs (own kernel source).
// By the four-subdivision identity a path only matters modulo four: states 0,2 internal -> direct edge of sign +,-;
// 1,3 internal -> one middle vertex with signs (+,+) or (+,-) after switching it. Switching old vertices makes every
// edge of a spanning tree of the kernel "positive". So test 2^m parities x 2^(m-k+1) signs on the full (k+r)-matrix.
// No compression to tree components. Determinants mod 2^31-1 exceed twice the Hadamard bound, so zero is decided exactly.
// argv[1]=parity of r to test (1: odd order, 0: even-order positive control), argv[2]=lo argv[3]=hi kernel index.
// With argv[1]=2: read one weighted matrix check of a given graph (stdin: n m, then edges) = odd positive control.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <iostream>
#include <numeric>
#include <cstring>
typedef long long ll; const ll P=2147483647LL;
static ll inv(ll a){ll r=1,e=P-2;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
static int A[64][64],n;
static bool nonsing(int skip){static ll M[64][64];int h=0;
 for(int i=0;i<n;i++)if(i!=skip){int c=0;for(int j=0;j<n;j++)if(j!=skip)M[h][c++]=(A[i][j]+P)%P;h++;}
 for(int i=0;i<h;i++){int t=i;while(t<h&&!M[t][i])t++;if(t==h)return false;if(t!=i)for(int j=i;j<h;j++)std::swap(M[i][j],M[t][j]);
  ll q=0;for(int u=i+1;u<h;u++)if(M[u][i]){if(!q)q=inv(M[i][i]);ll f=P-M[u][i]*q%P;for(int v=i;v<h;v++)if(M[i][v])M[u][v]=(M[u][v]+f*M[i][v])%P;}}
 return true;}
int main(int c,char**v){int mode=atoi(v[1]);
 if(mode==2){int m,a,b;std::cin>>n>>m;while(m--){std::cin>>a>>b;A[a][b]=A[b][a]=1;}int z=0;for(int i=0;i<n;i++)z+=!nonsing(i);printf("control n=%d nonsingular=%d singular cards=%d\n",n,(int)nonsing(-1),z);return 0;}
 int lo=atoi(v[2]),hi=atoi(v[3]);int k,m0;ll masks=0,tests=0,hits=0,ker=0;int idx=0;
 while(std::cin>>k>>m0){std::vector<int>a,b;for(int i=0;i<m0;i++){int x,y,w;std::cin>>x>>y>>w;while(w--){a.push_back(x);b.push_back(y);}}
  int m=a.size();auto comp=[&](int s,int*tree){std::vector<int>p(k);std::iota(p.begin(),p.end(),0);int q=k;for(int i=0;i<m;i++){if(tree)tree[i]=0;if(i==s)continue;int x=a[i],y=b[i];while(p[x]!=x)x=p[x];while(p[y]!=y)y=p[y];if(x!=y){p[x]=y;q--;if(tree)tree[i]=1;}}return q;};
  bool br=false;for(int i=0;i<m;i++)if(comp(i,0)>1)br=true;if(br)continue;
  if(idx<lo||idx>=hi){idx++;continue;}idx++;ker++;
  int tree[40];comp(-1,tree);std::vector<int>ct;for(int i=0;i<m;i++)if(!tree[i])ct.push_back(i);
  for(int M=0;M<(1<<m);M++){int r=__builtin_popcount(M);if(r%2!=mode)continue;if(r>k)continue; // r>k forces dependent columns: singular
   n=k+r;masks++;
   if(mode){unsigned R[64]={},B[64]={};int mid=k,rk=0;for(int i=0;i<m;i++)if(M>>i&1){R[a[i]]^=1u<<mid;R[b[i]]^=1u<<mid;R[mid]=1u<<a[i]|1u<<b[i];mid++;}else{R[a[i]]^=1u<<b[i];R[b[i]]^=1u<<a[i];}
    for(int i=0;i<n;i++){unsigned x=R[i];while(x){int j=__builtin_ctz(x);if(!B[j]){B[j]=x;rk++;break;}x^=B[j];}}
    if(rk>n-2)continue;} // odd order: rank n-1 mod 2 gives an odd card
   for(int s=0;s<(1<<ct.size());s++){int sg[40];for(int i=0;i<m;i++)sg[i]=1;for(size_t j=0;j<ct.size();j++)if(s>>j&1)sg[ct[j]]=-1;
    for(int i=0;i<n;i++)memset(A[i],0,n*sizeof(int));int mid=k;for(int i=0;i<m;i++)if(M>>i&1){A[a[i]][mid]=A[mid][a[i]]=1;A[b[i]][mid]=A[mid][b[i]]=sg[i];mid++;}else{A[a[i]][b[i]]+=sg[i];A[b[i]][a[i]]+=sg[i];}
    tests++;bool bad=false;for(int i=n-1;i>=0;i--)if(nonsing(i)){bad=true;break;}
    if(!bad&&nonsing(-1)){hits++;if(mode)printf("SURVIVOR k=%d mask=%d s=%d\n",k,M,s);}
   }}}
 printf("kernels %lld parity patterns %lld full tests %lld examples %lld\n",ker,masks,tests,hits);}
