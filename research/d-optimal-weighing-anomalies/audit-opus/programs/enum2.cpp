// independent enumerator: argv N r a u M ; prints every S (up to weak symmetry) with
// N*||S||^2-2||g||^2<=M, row sums g, class sizes u,N-u, 1^T S 1=4a, |g_i|<=2a
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll INF=1e15;
int N,r,a,u; ll M; int typ[16]; ll S[16][16]; ll g[16]; long cnt=0,ng=0;
map<array<int,3>,ll> memo; int rm;
// min sum squares of k entries ==r mod4 and l entries ==r+2 mod 4 with given sum, by plain DP
ll ms(int k,int l,int s){ if(k+l==0) return s==0?0:INF; array<int,3> key{k,l,s}; auto it=memo.find(key); if(it!=memo.end())return it->second;
 ll b=INF; int c=(k>0? r:r+2)%4; c=(c+4)%4; for(int x=-40+c;x<=40;x+=4){ if(abs(s-x)>40*(k+l-1)+40) continue; ll q=(k>0?ms(k-1,l,s-x):ms(k,l-1,s-x)); if(q<INF) b=min(b,q+(ll)x*x);} return memo[key]=b;}
ll res[16];
void rowfill(int i,int j,ll bud,ll rowrest,int k,int l);
ll futr(int i){ // lower bound for block of vertices >i given residuals
 ll t=0; for(int h=i+1;h<N;h++){int k=0,l=0; for(int j=i+1;j<N;j++) if(j!=h){ if(typ[j]==typ[h])k++; else l++;} ll q=ms(k,l,res[h]); if(q>=INF)return INF; t+=q;} return t;}
void nextrow(int i,ll bud){ if(i==N-1){ if(res[N-1]!=0) return; cnt++; for(int x=0;x<N;x++)for(int y=0;y<N;y++)printf("%lld ",S[x][y]); puts(""); return;}
 int k=0,l=0; for(int j=i+1;j<N;j++){ if(typ[j]==typ[i])k++; else l++;} rowfill(i,i+1,bud,res[i],k,l);}
void rowfill(int i,int j,ll bud,ll rr,int k,int l){
 if(j==N){ if(rr!=0) return; if(futr(i)>bud) return; nextrow(i+1,bud); return;}
 bool same=typ[i]==typ[j]; int c=((same?r:r+2)%4+4)%4; int k2=k-same,l2=l-!same;
 bool tie=false; if(j>i+1&&typ[j]==typ[j-1]&&g[j]==g[j-1]){tie=true; for(int h=0;h<i;h++) if(S[h][j]!=S[h][j-1]) tie=false;}
 for(int x=-40+c;x<=40;x+=4){ if(tie&&x<S[i][j-1]) continue; if(2LL*x*x>bud) continue; ll q=ms(k2,l2,rr-x); if(q>=INF||2LL*x*x+2*q>bud) continue;
  S[i][j]=S[j][i]=x; res[j]-=x; rowfill(i,j+1,bud-2LL*x*x,rr-x,k2,l2); res[j]+=x;}}
ll cst(int i,int x){int b=i<u?u:N-u; ll q=ms(b-1,N-b,x-r); return q>=INF?INF:N*(r*r+q)-2LL*x*x;}
ll GC; map<array<int,3>,ll> sm; ll sfx(int i,int s,int p);
map<pair<int,int>,ll> cm; ll suf(int i,int s){ if(i==N)return s==0?0:INF; auto k=make_pair(i,s); auto it=cm.find(k); if(it!=cm.end())return it->second; ll b=INF; for(int x=-2*a;x<=2*a;x+=4){ll c=cst(i,x); if(c>=INF)continue; ll q=suf(i+1,s-x); if(q<INF)b=min(b,c+q);} return cm[k]=b;}
// p=-1: squares only; p>=0: cost+p*square
ll sfx(int i,int s,int p){ if(i==N)return s==0?0:INF; array<int,3> k{i,s,p}; auto it=sm.find(k); if(it!=sm.end())return it->second; ll b=INF; for(int x=-2*a;x<=2*a;x+=4){ll c=cst(i,x); if(c>=INF)continue; ll q=sfx(i+1,s-x,p); if(q<INF)b=min(b,(p<0?0:c)+(p<0?1:p)*(ll)x*x+q);} return sm[k]=b;}
void gg(int i,int s,ll lim){ if(suf(i,s)>lim) return; {ll q=0; for(int h=0;h<i;h++)q+=g[h]*g[h]; ll rem=GC-q; if(sfx(i,s,-1)>rem)return; for(int p:{1,2,3,5,8}) if(sfx(i,s,p)>lim+p*rem) return;} if(i==N){ ng++; ll G=0; for(int h=0;h<N;h++)G+=g[h]*g[h]; ll b=(M+2*G); b= b>=0? b/N : -1; b-=N*(ll)r*r; if(b<0)return; for(int h=0;h<N;h++){res[h]=g[h]-r;S[h][h]=r;} nextrow(0,b); return;}
 for(int x=-2*a;x<=2*a;x+=4){ if(i&&i!=u&&x<g[i-1])continue; ll c=cst(i,x); if(c>=INF)continue; g[i]=x; gg(i+1,s-x,lim-c);} }
int main(int c,char**v){N=atoi(v[1]);r=atoi(v[2]);a=atoi(v[3]);u=atoi(v[4]);M=atoll(v[5]); GC=c>6?atoll(v[6]):(ll)1e12; for(int i=0;i<N;i++)typ[i]=i>=u; gg(0,4*a,M); fprintf(stderr,"%d %d %d %d %lld g=%ld S=%ld\n",N,r,a,u,M,ng,cnt);}
