// Independent cell enumeration. y sample = mediant of consecutive Farey-type breakpoints; x cells = gaps between lines.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
struct Fr{ll n,d;Fr(ll a=0,ll b=1){ll g=__gcd(a<0?-a:a,b);if(!g)g=1;n=a/g;d=b/g;}bool operator<(const Fr&o)const{return n*o.d<o.n*d;}bool operator==(const Fr&o)const{return n==o.n&&d==o.d;}};
struct Cell{vector<int>t;Fr inf;};
vector<Cell> cells(int r,int Q){ // region x>0,y>0,x+ry<Q
 set<Fr> ys;for(int d=1;d<=r;d++)for(int a=0;a*r<=Q*d;a++)ys.insert(Fr(a,d));vector<Fr>Y(ys.begin(),ys.end());vector<Cell>out;
 for(size_t z=0;z+1<Y.size();z++){Fr lo=Y[z],hi=Y[z+1];ll yn=lo.n+hi.n,yd=lo.d+hi.d; // mediant
  // x in units 1/yd: lines x = j*yd - i*yn
  set<ll>X;for(int i=0;i<=r;i++)for(int j=0;j<=Q;j++){ll x=j*yd-i*yn;if(x>=0&&x<=Q*yd-r*yn)X.insert(x);}
  vector<ll>xs(X.begin(),X.end());for(size_t c=0;c+1<xs.size();c++){ll x2=xs[c]+xs[c+1];Cell C;for(int i=0;i<=r;i++){ll v=x2+2*i*yn;assert(v%(2*yd)!=0);C.t.push_back(v/(2*yd));}
   Fr best(0,1);for(int i=0;i<=r;i++){Fr f(C.t[i]*lo.d+(r-i)*lo.n,lo.d);if(best<f)best=f;}C.inf=best;out.push_back(C);}}
 return out;}
bool pass(const Cell&C,int r,int p,const vector<int>&a){for(int d=0;d<p;d++){ll seen=0;bool ok=false;for(int i=0;i<r&&!ok;i++)if(C.t[i]==C.t[i+1]){int v=(i*d+a[C.t[i]])%p;if(seen>>v&1)ok=true;seen|=1LL<<v;}if(!ok)return false;}return true;}
// optimality: is there a with all cells of inf*p<=V passing?
int R,P,QQ;vector<vector<vector<array<int,3>>>> cons;ll nodes;
vector<int>A;bool dfs(int m){nodes++;if(m==QQ)return true;for(int v=0;v<P;v++){A[m]=v;bool ok=true;for(auto&c:cons[m]){bool h=false;for(auto&e:c)if((A[e[0]]-A[e[1]]+e[2])%P==0){h=true;break;}if(!h){ok=false;break;}}if(ok&&dfs(m+1))return true;}return false;}
bool feasible(int r,int p,Fr V,const vector<Cell>&cs){R=r;P=p;QQ=r-1;cons.assign(QQ,{});A.assign(QQ,0);set<vector<array<int,3>>>uniq;
 for(auto&C:cs){if(V<Fr(C.inf.n*p,C.inf.d))continue;for(int d=0;d<p;d++){bool autop=false;set<array<int,3>>s;for(int i=0;i<r;i++)if(C.t[i]==C.t[i+1])for(int j=i+1;j<r;j++)if(C.t[j]==C.t[j+1]){int k=((i-j)*d%p+p)%p;int u=C.t[i],v=C.t[j];if(u==v){if(k==0)autop=true;}else s.insert({v,u,(p-k)%p});}
   // collision: i d+a_u = j d+a_v  <=> a_v-a_u-(i-j)d=0
   if(!autop){if(s.empty())return false;uniq.insert(vector<array<int,3>>(s.begin(),s.end()));}}}
 for(auto&c:uniq){int m=0;for(auto&e:c)m=max(m,max(e[0],e[1]));cons[m].push_back(c);}
 for(auto&v:cons)sort(v.begin(),v.end(),[](auto&a,auto&b){return a.size()<b.size();});
 A[0]=0;return dfs(1);}
int main(int ac,char**av){int rmax=ac>1?atoi(av[1]):13;
 struct T{int r,p;vector<int>a;ll n,d;};vector<T>tb={{6,3,{0,1,1,0},7,2},{7,4,{0,2,0,2,0},23,5},{8,4,{0,2,0,2,0,0},26,5},{9,6,{0,0,2,0,0},5,1},{10,6,{0,0,0,2,0,3},6,1},{11,8,{0,0,2,0,2,0,0},7,1},{12,8,{0,0,2,0,2,0,0,2},8,1},{13,8,{0,0,0,2,0,2,0,0,4},9,1},{14,10,{0,1,3,1,3,9,3,0,0},65,8},{15,12,{0,0,2,0,6,6,0,10,0,0},10,1}};
 for(auto&t:tb){int q=(t.n+t.d-1)/t.d;assert((int)t.a.size()==q);auto cs=cells(t.r,q);Fr S(q,1);int f=0;for(auto&c:cs)if(!pass(c,t.r,t.p,t.a)){f++;if(c.inf<S)S=c.inf;}
  printf("r=%d p=%d cells=%zu failing=%d span=%lld/%lld slope=%lld/%lld table=%lld/%lld %s\n",t.r,t.p,cs.size(),f,S.n,S.d,Fr(S.n*t.p,S.d).n,Fr(S.n*t.p,S.d).d,t.n,t.d,(S<Fr(t.n,t.d))?"BAD":"ok");fflush(stdout);}
 for(auto&t:tb)if(t.r<=rmax){auto cs=cells(t.r,t.r-1);Fr V(t.n*t.p,t.d);for(int p=2;p<=t.r-2;p++){if(!(V<Fr(p*(t.r-1),1))){printf("r=%d p=%d trivial\n",t.r,p);continue;}nodes=0;bool f=feasible(t.r,p,V,cs);printf("r=%d p=%d beat %lld/%lld: %s nodes=%lld\n",t.r,p,V.n,V.d,f?"FEASIBLE!":"impossible",nodes);fflush(stdout);}}
}
