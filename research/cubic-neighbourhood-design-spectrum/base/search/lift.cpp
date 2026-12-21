// Heuristic search: generate cubic lifts, then cover residual pair orbits
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
constexpr int N=36,C=300,S=200;
int n,q,p;
int adj[N][N], d[N], nb[N][3], permu[N], rep[N][N], key[N][N];
void edge(int a,int b){
 adj[a][b]=adj[b][a]=1;
 nb[a][d[a]++]=b;nb[b][d[b]++]=a;
}
int cols,rows;
int quad[20000][4], item[20000][7], loc[20000][6],len[20000];
int options[C][S],sz[80][C], avail[C], indexof[C],answer[80];
ll nodes,limit,seen,valid,total;
int period[20000], orbit_size[C];
void add(int a,int b,int c,int e){
 int &r=rows; int t[]={a,b,c,e}; int k=0;
 using U=unsigned long long;
 U mask=(1ULL<<a)|(1ULL<<b)|(1ULL<<c)|(1ULL<<e);
 int h=0;U m;
 do{
  m=0;for(int &x:t){x=permu[x];m|=1ULL<<x;}
  if(m<mask)return;
  ++h;
 }while(m!=mask);
 period[r]=h;
 for(int i=0;i<4;i++) for(int j=0;j<i;j++){
  int id=key[t[i]][t[j]];
  int l=0;while(l<k&&item[r][l]!=id)l++;
  if(l==k)item[r][k++]=id;
  orbit_size[id]-=h;
 }
 bool good=true;
 for(int i=0;i<k;i++)if(orbit_size[item[r][i]]!=0)good=false;
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)orbit_size[key[t[i]][t[j]]]+=h;
 if(!good)return;
 for(int j=0;j<k;j++){
  int id=item[r][j], pos=sz[0][id]++;
  assert(pos<S);
  options[id][pos]=6*r+j;loc[r][j]=pos;
 }
 memcpy(quad[r],t,sizeof t);len[r++]=k;
}
void swapcol(int i,int j){
 swap(avail[i],avail[j]); indexof[avail[i]]=i;indexof[avail[j]]=j;
}
bool cover(int dep,int cnt){
 if(!cnt){
  cout<<n<<"\n";
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[i][j])cout<<j<<" "<<i<<"\n";
  for(int j=0;j<dep;j++){
   auto a=quad[answer[j]];
   int t[]={a[0],a[1],a[2],a[3]};
   for(int h=0;h<period[answer[j]];h++){
    for(int x:t)cout<<x<<" ";
    cout<<"\n";
    for(int &x:t)x=permu[x];
   }
  }
  cout.flush();return true;
 }
 if(++nodes>limit)return false;
 int *s=sz[dep],*u=sz[dep+1], best=avail[0];
 for(int i=1;i<cnt;i++)if(s[avail[i]]<s[best])best=avail[i];
 int num=s[best];
 for(int z=0;z<num;z++){
  int r=options[best][z]/6;
  int nc=cnt;
  for(int h=0;h<len[r];h++)swapcol(indexof[item[r][h]],--nc);
  memcpy(u,s,cols*sizeof(int));
  bool ok=true;
  for(int h=0;h<len[r]&&ok;h++){
   int id=item[r][h];
   for(int j=0;j<s[id]&&ok;j++){
    int a=options[id][j]/6;
    for(int l=0;l<len[a];l++){
     int c=item[a][l];if(indexof[c]>=nc)continue;
     int x=loc[a][l]; if(x>=u[c])continue;
     int y=--u[c], other=options[c][y];
     swap(options[c][x],options[c][y]);loc[a][l]=y;loc[other/6][other%6]=x;
     if(!y){ok=false;break;}
    }
   }
  }
  answer[dep]=r;
  if(ok&&cover(dep+1,nc))return true;
  if(nodes>limit)return false;
 }
 return false;
}
bool solve(){
 seen++;
 for(int i=0;i<n;i++){
  unsigned long long b=1ULL<<i;
  for(int j:nb[i]){
   b|=1ULL<<j;
   for(int k:nb[j])b|=1ULL<<k;
  }
  if(__builtin_popcountll(b)!=10)return false;
  for(int j=0;j<n;j++)key[i][j]=((b>>j)&1)?-2:-1;
 }
 valid++;
 cols=rows=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(key[i][j]==-1){
   int a=i,b=j;orbit_size[cols]=0;do{
     orbit_size[cols]++;
     key[a][b]=key[b][a]=cols;
     a=permu[a];b=permu[b];
   }while(!((a==i&&b==j)||(a==j&&b==i)));
   cols++;
 }
 memset(sz[0],0,sizeof sz[0]);
 for(int a=0;a<n-1;a++)
 for(int b=a+1;b<n;b++)if(key[a][b]>=0)
 for(int c=b+1;c<n;c++)if(key[a][c]>=0&&key[b][c]>=0)
 for(int e=c+1;e<n;e++)if(key[a][e]>=0&&key[b][e]>=0&&key[c][e]>=0){
  add(a,b,c,e);
 }
 for(int i=0;i<cols;i++)indexof[i]=avail[i]=i;
 nodes=0;
 bool found=cover(0,cols);
 total+=nodes;
 if(found || valid%10000==0)cerr<<seen<<" "<<valid<<" "<<rows<<" "<<nodes<<" "<<total<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 return found;
}
mt19937 rng;
void init(){
 memset(adj,0,sizeof adj);memset(d,0,sizeof d);
}
void link_orbit(int a,int b){
 int x=a,y=b;
 do{
  if(!adj[x][y])edge(x,y);
  x=permu[x];y=permu[y];
 }while(x!=a||y!=b);
}
int main(int argc,char **argv){
 n=atoi(argv[1]);p=atoi(argv[2]);q=n/p;limit=atoll(argv[3]);rng.seed(atoi(argv[4]));
 for(int i=0;i<n;i++){
  int l=i<q*p?p:n%p;
  int base=i<q*p?i-i%p:q*p;
  permu[i]=base+(i-base+1)%l;
 }
 vector<int>stubs;
 for(int i=(n%p!=0);i<3*q;i++)stubs.push_back(i/3);
 for(;;){
  init();
  if(n%p){
    if(n%p==2)edge(n-1,n-2);
    link_orbit(0,p*q);
  }
  shuffle(stubs.begin(),stubs.end(),rng);
  bool ok=true;
  int size=stubs.size(), nd=size%2;
  if(p%2==0)nd+=2*(rng()%((q-nd)/2+1));
  for(int i=0;i<nd;i++){
   int a=stubs[i]*p;
   if(adj[a][a+p/2]){ok=false;break;}
   link_orbit(a,a+p/2);
  }
  for(int i=nd;ok&&i<size;i+=2){
   int a=stubs[i]*p,b=stubs[i+1]*p,z=rng()%p;
   if(adj[a][b+z]||(a==b&&(!z||2*z==p))){ok=false;break;}
   link_orbit(a,b+z);
  }
  if(ok&&solve())return 0;
 }
}
