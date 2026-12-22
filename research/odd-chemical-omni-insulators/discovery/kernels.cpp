// Discovery only. Cubic loopless bridgeless multigraphs by edge pair extensions.
#include <bits/stdc++.h>
using namespace std;
using E=pair<int,int>;
using G=vector<E>;
struct Adj{
 int a[24][3],d[24]={},n;
 Adj(const G &g):n(g.size()*2/3){
 for(auto [i,j]:g)a[i][d[i]++]=j,a[j][d[j]++]=i;
 }
 using U=uint64_t;
 U c[24];
 U hashkey(){
 fill_n(c,n,7);
 for(int i=0;i<n;i++){ unsigned m=1u<<i; for(int j:a[i])m|=1u<<j; unsigned s=m; for(int j:a[i])for(int k:a[j])s|=1u<<k; unsigned h=s; for(unsigned z=s;z;z&=z-1)for(int u:a[__builtin_ctz(z)])h|=1u<<u;c[i]+=__builtin_popcount(h)*1511+__builtin_popcount(s)*71+__builtin_popcount(m)*13; }
 U r[24],key=0;
 for(int t=0;t<6;t++){
 for(int i=0;i<n;i++){
 auto [x,y,z]=a[i];
 r[i]=(c[x]+c[y]+c[z]+31*c[i])*0xc6a4a7935bd1e995ULL;
 r[i]^=r[i]>>27;
 }
 // seed distinguish triangles and multiplicities by walks
 if(t==0)for(int i=0;i<n;i++)for(int j:a[i])for(int k:a[j]){
 if(k==i)r[i]+=1;for(int l:a[k])if(l==i)r[i]+=101;
 }
 copy_n(r,n,c);
 }
 for(int i=0;i<n;i++)key+=c[i];
 return key;
 }
 int p[24],q[24],ord[24];
 bool dfs(int k,Adj &b){
 if(k==n)return true;
 int i=ord[k],s=-1;
 for(int j:a[i])if(p[j]>=0)s=p[j];
 for(int z=0;z<(s<0?n:3);z++){
 int v=s<0?z:b.a[s][z];
 if(q[v]!=-1||c[i]!=b.c[v])continue;
 int cnt=0;
 for(int j:a[i])if(p[j]!=-1){
 cnt++;
 int t=0;for(int w:b.a[v])t+=w==p[j];
 for(int h:a[i])t-=h==j;
 if(t)goto skip;
 }
 for(int w:b.a[v])cnt-=q[w]!=-1;
 if(cnt)continue;
 p[i]=v;q[v]=i;
 if(dfs(k+1,b))return true;
 p[i]=q[v]=-1;
 skip:;
 }
 return false;
 }
 bool iso(Adj &b){
 fill_n(p,n,-1);fill_n(q,n,-1);
 int m=0;ord[m++]=0;p[0]=1;
 for(int k=0;k<m;k++)for(int j:a[ord[k]])if(p[j]<0)ord[m++]=j,p[j]=1;
 fill_n(p,n,-1);
 return dfs(0,b);
 }
};
int main(int argc,char**argv){
 vector<G> gs={{{0,1},{0,1},{0,1}}};
 for(int n=2;n<=atoi(argv[1]);n+=2){
 cerr<<n<<" "<<gs.size()<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 ofstream f("k"+to_string(n));
 for(auto &g:gs){for(auto [i,j]:g)f<<char(65+i)<<char(65+j);f<<'\n';}
 f.close();
 if(n+2>atoi(argv[1]))break;
 unordered_multimap<uint64_t,int> seen;
 vector<G> out;
 if(n==18){out.reserve(3600000);seen.reserve(3600000);}
 for(auto &g:gs){
 for(int i=0;i<g.size();i++)for(int j=i;j<g.size();j++){
 if(i&&g[i]==g[i-1])continue;
 if(j>i+1&&g[j]==g[j-1])continue;
 G h;h.reserve(g.size()+3);
 for(int t=0;t<g.size();t++)if(t!=i&&t!=j)h.push_back(g[t]);
 auto [a,b]=g[i];auto [x,y]=g[j];
 h.emplace_back(a,n);h.emplace_back(n,n+1);h.emplace_back(y,n+1);
 if(i==j)h.emplace_back(n,n+1);
 else h.emplace_back(b,n),h.emplace_back(x,n+1);
 Adj l(h);auto key=l.hashkey();
 auto [s,e]=seen.equal_range(key);
 for(;s!=e;s++){Adj r(out[s->second]);r.hashkey();if(l.iso(r))break;}
 if(s==e){
 sort(h.begin(),h.end());seen.emplace(key,out.size());out.push_back(move(h));}
 }
 }
 gs=move(out);
 }
}
