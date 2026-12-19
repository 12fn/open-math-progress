// Input from generate.py on stdin. Arguments are the profile and witness
// output paths, optionally an initial profile to resume and a hint file.
// Hints can skip successful searches. They play no role in verification.
// A cyclic word stores selected indices mod 64. Remove stale bits on the
// way down. Longer edges and overflow use direct membership tests.
#include <bits/stdc++.h>
using namespace std;
constexpr int N=512;
using U=uint64_t;
int n,m,ub[N+1],sel[N];
string v[N];
long long nodes;
vector<vector<int>> edges[N];
struct Group{
 U t[8][256]{};
 vector<array<int,3>> overflow;
};
Group table[N];
unsigned char pick[N];
void prepare(int i){
 auto &e=edges[i];sort(e.begin(),e.end());
 auto &g=table[i];
 int p=0;
 for(auto &cl:e){
    if(cl.back()-i>=64||p==64){
      g.overflow.push_back({cl[0],cl[1],cl.back()});
      continue;
    }
    for(int j=0;j<8;j++){
      int need=0;
      for(int k:cl)if(k/8%8==j)need|=1<<(k%8);
      for(int l=need;l<256;l=(l+1)|need)g.t[j][l]|=U(1)<<p;
    }
    p++;
 }
}
inline bool ok(int i,U chosen){
 auto &g=table[i];
 U mask=~0ULL;
 for(int j=0;j<8;j++)mask&=g.t[j][(chosen>>(8*j))&255];
 if(mask)return false;
 for(auto &a:g.overflow){
   auto test=[](int k){return pick[k];};
   if(1&test(a[0])&test(a[1])&test(a[2]))return false;
 }
 return true;
}
int lo[N+1];
bool visit(int d,int end,int k,U bits){
 nodes++;
 for(int i=end-1;i>=lo[k];i--){
  U bit=U(1)<<(i%64);
  bits &= ~bit;
  if(!ok(i,bits))continue;
  sel[d]=i;
  pick[i]=1;
  if(k==1||visit(d+1,i,k-1,bits|bit))return true;
  pick[i]=0;
 }
 return false;
}
int main(int argc,char**argv){
 cin>>n>>m;assert(n<N);for(int i=0;i<n;i++)cin>>v[i];
 for(int i=0;i<m;i++){
  int k,a;cin>>k>>a;vector<int> e(k-1);
  for(int &x:e)cin>>x;
  edges[a].push_back(e);
 }
 for(int i=0;i<n;i++)prepare(i);
 int start=0;
 if(argc>3){
   ifstream prev(argv[3]);
   while(start<n && prev>>ub[start+1]) start++;
 }
 vector<string> hint(n);
 if(argc>4){
   ifstream guess(argv[4]);int r,k;string s;
   while(guess>>r>>k>>s){
     assert(r>0&&int(s.size())==r&&count(s.begin(),s.end(),'1')==k);
     int h=0;
     for(int i=0;i<min(r,n);i++){
       if(s[i]=='1')h++;
       if(h>count(hint[i].begin(),hint[i].end(),'1'))hint[i]=s.substr(0,i+1);
     }
   }
 }
 ofstream cert(argv[1]);
 for(int i=0;i<n;i++){
  memset(pick,0,sizeof(pick));nodes=0;
  int goal=ub[i]+1;lo[goal]=i;
  if(i<start){cert<<ub[i+1]<<endl;continue;}
  bool yes=false;
  if(count(hint[i].begin(),hint[i].end(),'1')>=goal){
    int d=0;U bits=0;
    for(int j=i;j>=0;j--){
       bits &= ~(U(1)<<(j%64));
       if(hint[i][j]!='1')continue;
       assert(ok(j,bits));
       sel[d++]=j;bits|=U(1)<<(j%64);pick[j]=1;
    }
    yes=true;
  }else yes=visit(0,i+1,goal,0);
  ub[i+1]=goal-!yes;
  if(yes){
    ofstream out(argv[2]);
    for(int t=goal-1;t>=0;t--)out<<v[sel[t]]<<' ';
    out<<'\n';
  }
  cert<<ub[i+1]<<endl;
  cerr<<i+1<<" "<<ub[i+1]<<" "<<nodes<<" "<<clock()*1e-6<<endl;
 }
}
