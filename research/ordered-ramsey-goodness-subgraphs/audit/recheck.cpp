// second checker: Pruefer enumeration + subset-cover test. args: k hostfile fmt(w=C5 word, p=pairs 1 blue)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t W; 
int main(int ac,char**av){int k=atoi(av[1]),N=2*k-1;ifstream f(av[2]);char fm=av[3][0];
 vector<vector<int>> S;{vector<int> c(k);iota(c.begin(),c.end(),0);while(1){S.push_back(c);int i=k-1;while(i>=0&&c[i]==N-k+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<k;j++)c[j]=c[j-1]+1;}}
 size_t L=(S.size()+63)/64; vector<vector<W>> B; string s; int bad=0;
 while(f>>s){vector<vector<char>> bl(N,vector<char>(N,0));int q=0;if((int)s.size()!=(fm=='w'?N:N*(N-1)/2)){puts("BAD LINE");return 1;}
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){bool x;if(fm=='p')x=s[q++]=='1';else{int d=(s[a]-s[b]+5)%5;x=(d==2||d==3);}bl[a][b]=x;}
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)if(bl[a][b]&&bl[a][c]&&bl[b][c])bad++;
  vector<W> v(k*k*L,0);for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(size_t i=0;i<S.size();i++)if(bl[S[i][a]][S[i][b]])v[(a*k+b)*L+i/64]|=1ull<<(i%64);B.push_back(v);}
 vector<W> full(L,~0ull);if(S.size()%64)full[L-1]=(1ull<<(S.size()%64))-1;
 long all=0,cand=0,ds=0,un=0,vac=0;vector<int> ord(B.size());iota(ord.begin(),ord.end(),0);
 long tot=1;for(int i=0;i<k-2;i++)tot*=k;
 for(long x=0;x<tot;x++){vector<int> p;long y=x;for(int i=0;i<k-2;i++){p.push_back(y%k);y/=k;}vector<int> d(k,1);for(int c:p)d[c]++;vector<pair<int,int>> E;
  for(int c:p){int l=0;while(d[l]!=1)l++;E.push_back({min(l,c),max(l,c)});d[l]--;d[c]--;}int u=-1;for(int v=0;v<k;v++)if(d[v]==1){if(u<0)u=v;else E.push_back({u,v});}
  all++;int r=k,t=-1;bool e=false;for(auto[a,b]:E){if(a==0&&b==k-1)e=true;if(a==0)r=min(r,b);if(b==k-1)t=max(t,a);}if(e||t>=r)continue;
  bool dd=r==t+1;for(auto[a,b]:E)dd&=(a==t&&b==r)||(a<t&&b==r)||(a==t&&b>r);if(dd){ds++;continue;}cand++;bool ok=false;
  for(size_t i=0;i<ord.size()&&!ok;i++){auto&v=B[ord[i]];bool c=true;for(size_t w=0;w<L&&c;w++){W z=0;for(auto[a,b]:E)z|=v[(a*k+b)*L+w];c=z==full[w];}if(c){ok=true;rotate(ord.begin(),ord.begin()+i,ord.begin()+i+1);}}un+=!ok;}
 printf("k=%d hosts=%zu blue triangles=%d trees=%ld doublestars=%ld cand=%ld NOT EXCLUDED=%ld\n",k,B.size(),bad,all,ds,cand,un);}
