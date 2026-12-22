// Floating point competitors for 10<=h<=40. Independent of the author's formulas:
// glue hexagons, invert the biadjacency matrix for bond probabilities, invert the grounded Laplacian.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <random>
#include <algorithm>
#include <functional>
using namespace std; typedef vector<vector<double>> Mat;
struct Sys{ vector<array<int,6>> to, te; };           // to[c][e] = cell or -1
int addc(Sys&s,int c,int e){ array<int,6>a,b; a.fill(-1); b.fill(0); int d=s.to.size(); a[0]=c;b[0]=e; s.to.push_back(a); s.te.push_back(b); if(d){ s.to[c][e]=d; s.te[c][e]=0;} return d; }
Sys root(){ Sys s; array<int,6>a,b;a.fill(-1);b.fill(0); s.to.push_back(a); s.te.push_back(b); return s; }
bool legal(const Sys&s,int c,int e){ return s.to[c][e]<0&&s.to[c][(e+1)%6]<0&&s.to[c][(e+5)%6]<0; }
int run(Sys&s,int c,int e,int k){ while(k--){ c=addc(s,c,e); e=3; } return c; }
void inv(Mat&A){ int n=A.size(); vector<int> piv(n); vector<vector<double>> M(n,vector<double>(2*n));
 for(int i=0;i<n;i++){ for(int j=0;j<n;j++)M[i][j]=A[i][j]; M[i][n+i]=1; }
 for(int k=0;k<n;k++){ int p=k; for(int i=k;i<n;i++) if(fabs(M[i][k])>fabs(M[p][k]))p=i; swap(M[p],M[k]); double q=1/M[k][k]; for(int j=k;j<2*n;j++)M[k][j]*=q;
  for(int i=0;i<n;i++) if(i!=k&&M[i][k]!=0){ double f=M[i][k]; for(int j=k;j<2*n;j++)M[i][j]-=f*M[k][j]; } }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=M[i][n+j]; }
double K(const Sys&s){ int h=s.to.size(),n=4*h+2; vector<array<int,6>>V(h); vector<char>done(h); int m=6; for(int i=0;i<6;i++)V[0][i]=i; done[0]=1; vector<int>st{0};
 while(st.size()){ int c=st.back(); st.pop_back(); for(int e=0;e<6;e++){ int d=s.to[c][e]; if(d<0||done[d])continue; int f=s.te[c][e]; V[d].fill(-1); V[d][f]=V[c][(e+1)%6]; V[d][(f+1)%6]=V[c][e]; for(int i=0;i<6;i++)if(V[d][i]<0)V[d][i]=m++; done[d]=1; st.push_back(d);} }
 if(m!=n)abort(); set<pair<int,int>>E; for(auto&r:V)for(int i=0;i<6;i++){int a=r[i],b=r[(i+1)%6]; E.insert({min(a,b),max(a,b)});}
 vector<vector<int>>ad(n); for(auto&e:E){ad[e.first].push_back(e.second);ad[e.second].push_back(e.first);} vector<int>col(n,-1),id(n); col[0]=0; st={0}; while(st.size()){int u=st.back();st.pop_back();for(int v:ad[u])if(col[v]<0){col[v]=1-col[u];st.push_back(v);}}
 int c[2]={0,0}; for(int i=0;i<n;i++)id[i]=c[col[i]]++; Mat B(n/2,vector<double>(n/2)); for(auto&e:E){int u=e.first,v=e.second; if(col[u])swap(u,v); B[id[u]][id[v]]=1;} inv(B);
 Mat L(n-1,vector<double>(n-1)); vector<double> sum(n); for(auto&e:E){int u=e.first,v=e.second; int a=col[u]?v:u,b=col[u]?u:v; double p=fabs(B[id[b]][id[a]]); sum[u]+=p;sum[v]+=p; if(u<n-1)L[u][u]+=p; if(v<n-1)L[v][v]+=p; if(u<n-1&&v<n-1){L[u][v]-=p;L[v][u]-=p;}}
 for(double x:sum) if(fabs(x-1)>1e-8)abort(); inv(L); double t=0,a=0; for(int i=0;i<n-1;i++){t+=L[i][i];for(int j=0;j<n-1;j++)a+=L[i][j];} return n*t-a; }
Sys star(int a,int b,int c){ Sys s=root(); run(s,0,0,a);run(s,0,2,b);run(s,0,4,c); return s; }
Sys bal(int h){int H=h-1; return star(H/3,(H+1)/3,(H+2)/3);}
int nodes(const Sys&s){int q=0; for(auto&r:s.to){ vector<int>v; for(int e=0;e<6;e++)if(r[e]>=0)v.push_back(e); if(v.size()==3||(v.size()==2&&v[1]-v[0]!=3))q++; } return q;}
// two nodes: node one ports 0,(2),(4) with entering connecting run at port 0
Sys two(int a,int b,int k,int c,int d){ Sys s=root(); int e=run(s,0,0,k); run(s,0,2,a);run(s,0,4,b);run(s,e,2,c);run(s,e,4,d); return s; }
mt19937 rng(20261222);
Sys mutate(const Sys&s){ // drop a random leaf, attach a random cell; rebuild
 int h=s.to.size(); vector<int>lv; for(int i=0;i<h;i++){int g=0;for(int e=0;e<6;e++)g+=s.to[i][e]>=0; if(g==1)lv.push_back(i);} int x=lv[rng()%lv.size()]; int st=(x==0)?1:0; Sys t=root();
 function<void(int,int,int,int)> go=[&](int c,int ent,int nc,int nent){ for(int d=0;d<6;d++){int e=(ent+d)%6; if(e==ent&&nent>=0)continue; int y=s.to[c][e]; if(y<0||y==x)continue; int ne=((nent>=0?nent:0)+d)%6; int z=addc(t,nc,ne); go(y,s.te[c][e],z,0);} };
 go(st,0,0,-1); while(true){int c=rng()%t.to.size(),e=rng()%6; if(rng()%2){ // favour lengthening tips
   vector<int>l2; for(int i=0;i<(int)t.to.size();i++){int g=0,w=0;for(int f=0;f<6;f++)if(t.to[i][f]>=0){g++;w=f;} if(g==1&&rng()%3==0){c=i;e=(w+3)%6;}} }
  if(legal(t,c,e)){addc(t,c,e);break;}} return t; }
int main(int argc,char**argv){ string mode=argv[1]; int lo=atoi(argv[2]),hi=atoi(argv[3]);
 for(int h=lo;h<=hi;h++){ double w=K(bal(h)); int H=h-1; double best=0; string who; long cnt=0;
  if(mode=="star"){ for(int a=0;a<=H/3;a++)for(int b=a;b<=(H-a)/2;b++){int c=H-a-b; if(c-a<=1)continue; double x=K(star(a,b,c));cnt++; if(x>best){best=x;who=to_string(a)+","+to_string(b)+","+to_string(c);}} }
  if(mode=="two"){ for(int k=1;k<=H-2;k++)for(int s=1;s<H-k;s++){int u=H-k-s; if(s>u)continue; for(int a=0;a<=s;a++)for(int c=0;c<=u;c++){ if(a>s-a&&c>u-c)continue; Sys g=two(a,s-a,k,c,u-c); double x=K(g);cnt++; if(x>best){best=x;who=to_string(a)+","+to_string(s-a)+"|"+to_string(k)+"|"+to_string(c)+","+to_string(u-c);}}} }
  if(mode=="climb"){ int R=atoi(argv[4]),T=atoi(argv[5]); double glob=0; int hit=0; for(int r=0;r<R;r++){ Sys s=root(); if(r%2){ while((int)s.to.size()<h){int c=rng()%s.to.size(),e=rng()%6; if(legal(s,c,e))addc(s,c,e);} } else { int a=1+rng()%(H/4),b=rng()%(H/4),k=1+rng()%(H/4),c=1+rng()%(H/4); int d=H-a-b-k-c; s=two(a,b,k,c,d);} 
     double x=K(s); if(nodes(s)>=2&&x>best)best=x; for(int t=0;t<T;t++){Sys g=mutate(s); if((int)g.to.size()!=h)abort(); double y=K(g);cnt++; if(nodes(g)>=2)best=max(best,y); if(y>=x){x=y;s=g;}} glob=max(glob,x); if(fabs(x/w-1)<1e-9)hit++; if(x>w*(1+1e-9)){printf("COUNTEREXAMPLE h %d\n",h);return 1;} } who="climb reached/balanced "+to_string(glob/w)+" in "+to_string(hit)+"/"+to_string(R); }
  printf("%s h %d balanced %.10g cases %ld best other %.10g ratio %.6f %s\n",mode.c_str(),h,w,cnt,best,best/w,who.c_str()); fflush(stdout); if(best>=w*(1-1e-9)){puts("NOT STRICT");return 1;} }
}
