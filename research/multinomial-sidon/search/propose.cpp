// Heuristic for proposing a prefix profile. Never use this to accept an upper
// bound. Arguments are the initial prefix, the annealing log and a work budget.
// A sampled frontier tracks only the nearest 128 positions. We ignore supports
// spanning further here. The independent replay has no such truncation.
#include <bits/stdc++.h>
using namespace std;
constexpr int N=512;
using U=uint64_t;
int n,m,ub[N+1];
string v[N];

vector<vector<int>> edges[N];
struct Masks {
    U tab[8][256]{};
    void requireBits(int id, U bits) {
       for(int j=0;j<8;++j){
          int need=(bits>>(j*8))&255;
          for(int l=need;l<256;l=(l+1)|need)tab[j][l]|=U(1)<<id;
       }
    }
    U hit(U bits)const{
        U mask=~U(0);
        for(int j=0;j<8;++j)mask&=tab[j][(bits>>(j*8))&255];
        return mask;
    }
};
struct Group {
    Masks front;
    vector<Masks> extra;
    struct Far {U lo,hi;};
    vector<Far> distant;

};
Group table[N];

U B(int i){return U(1)<<(i%64);}
void prepare(int i){
 auto &e=edges[i];
 sort(e.begin(),e.end(),[](auto&a,auto&b){return a.back()<b.back();});
 auto &g=table[i];
 int p=0;
 for(auto &cl:e){
    U lo=0,hi=0;
    for(int k:cl){
       if(k-i<64) lo|=B(k);
       else hi|=B(k);
    }
    if(cl.back()-i>=128)continue;
    else if(hi) g.distant.push_back({lo,hi});
    else {
      if(p<64)g.front.requireBits(p,lo);
      else {
        if(p%64==0)g.extra.emplace_back();
        g.extra.back().requireBits(p%64,lo);
      }
      ++p;
    }
 }
}
inline bool ok(int i,U lo,U hi){
 auto &g=table[i];
 if(g.front.hit(lo))return false;
 for(auto &s:g.extra)if(s.hit(lo))return false;
 if(!hi)return true;
 for(auto &m:g.distant)if(!((m.hi&~hi)|(m.lo&~lo)))return false;

 return true;
}
int lo[N+1];
mt19937 gen(5);
struct St{U bits,high; int end;};
const int Cap=3000;
// When a level exceeds Cap, sample Cap states without replacement and
// rescale the weight assigned to each remaining state.
double size_est(int e,int k){
 vector<St> a={{0,0,e}},b;
 double fact=1,acc=1;
 for(int depth=0;depth<k;depth++){
    b.clear();
    for(auto st:a){
      auto [bits,high,end]=st;
      for(int i=end-1;i>=lo[k-depth];--i){
        U bit=B(i);
        high=(high&~bit)|(bits&bit);bits&=~bit;
        if(ok(i,bits,high))b.push_back({bits|bit,high,i});
      }
    }
    if(!b.size())break;
    acc+=b.size()*fact;
    if(b.size()>Cap){
      fact*=double(b.size())/Cap;
      for(int j=0;j<Cap;j++)swap(b[j],b[j+gen()%(b.size()-j)]);
      b.resize(Cap);
    }
    a.swap(b);
 }
 return acc;
}
int main(int argc,char**argv){
 cin>>n>>m;assert(n<N);for(int i=0;i<n;i++)cin>>v[i];
 for(int i=0;i<m;i++){
  int k,a;cin>>k>>a;vector<int> e(k-1);
  for(int &x:e)cin>>x;
  edges[a].push_back(e);
 }
 for(int i=0;i<n;i++)prepare(i);

 ifstream cert(argv[1]);int end=0;
 while(end<n&&cert>>ub[end+1])end++;
 ifstream guess(argv[2]);int r,x;string t;
 while(guess>>r>>x>>t) if(r>end) ub[r]=x;
 for(int j=1;j<=n;j++)ub[j]=max(ub[j-1],min(ub[j],ub[j-1]+1));

 for(int i=0;i<end;i++)lo[ub[i]+1]=i;
 double cap=stod(argv[3]),sum=0,part=0;
 for(int i=end;i<n;i++){
   int k=ub[i]+1;lo[k]=i;
   double a=0;int R=10;
   if(ub[i+1]>ub[i]) {part=0;continue;}
   for(int rep=0;rep<R;rep++)a+=size_est(i+1,k);
   a/=R;
   // An extra unit at this prefix avoids the corresponding replay subtree
   // but may make later proofs costlier. Only replay can establish validity.
   if(part+a>cap){part=0;ub[i+1]=k;}
   else{part+=a;sum+=a;ub[i+1]=k-1;}
   cerr<<i+1<<" "<<k<<" "<<ub[i+1]<<" "<<a<<" "<<sum<<endl;
 }
 for(int i=1;i<=n;i++)cout<<ub[i]<<endl;
}
