#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
using Mask=uint64_t;
int valuation(U x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
constexpr U t=U(-32);
U power(U x,int d){U r=1;while(d-->0)r*=x;return r;}
int v,m;
struct Goal {string k; U residue; int score,limit;};
vector<Goal> targets;
vector<pair<int,int>> edges;
long long nodes=0;
int sizes[64],base[64];
int pc(int x){return __builtin_popcount(x);}
struct Test {
 Mask support=0;
 vector<int> basis,vars;
 vector<Goal> good;
 vector<unsigned> inequalities;
 int upper,need,must,common,total;
 void solve(const U* a,int len,int *ids,int r,int n,int pivot,int sum,int loss){
    nodes++;
    if(sum>upper||loss<need)return;
    int bits=128;
    for(int j=1;j<len;j++)if(a[j]){
        int p=n*pc(j)+pc(j&((1u<<pivot)-1));
        bits=min(bits,5*p+valuation(a[j]));
    }
    U mask=bits==128?~U(0):(U(1)<<bits)-1;
    bool live=false;
    for(const auto& g:good)if(!((a[0]^g.residue)&mask)&&g.score<=loss&&(common==1||sum<=g.limit)){
        if(bits==128){
            cout<<"survivor "<<g.k<<" "<<support<<" "<<r;
            for(int j:basis)cout<<" "<<sizes[j];
            cout<<endl;
        }else {live=true;break;}
    }
    if(!live)return;
    if(pivot==r){solve(a,len,ids,r,n+1,0,sum,loss);return;}
    int e=ids[pivot];
    int next[32];for(int i=0;i<r-1;i++)next[i]=ids[i+(i>=pivot)];
    auto *b=new U[len/2];
    int step=1<<pivot;
    for(int j=0;j<len;j+=step*2)for(int h=0;h<step;h++)
        b[j/2+h]=a[j+h]+(a[j+h+step]<<(5*n));
    solve(b,len/2,next,r-1,n,pivot,sum,loss);
    delete[] b;
    sizes[e]++;
    if(!n)loss=score();
    solve(a,len,ids,r,n,pivot+1,sum+1,loss);
    sizes[e]--;
 }
 vector<unsigned> triples;
 int score(){
    int w=0;
    for(auto z:inequalities){
        int count=0;
        for(auto x=z;x;x&=x-1){
            int k=basis[__builtin_ctz(x)];
            count+=base[k]==sizes[k];
        }
        w+=max(count-1,0);
    }
    for(auto z:triples){
        bool ok=true;
        for(auto x=z;x;x&=x-1){
            int k=basis[__builtin_ctz(x)];
            if(sizes[k]>base[k])ok=false;
        }
        w+=ok;
    }
    return w;
 }
 void check(string line){
    total=0;
    for(int i=0;i<int(edges.size());i++)if(line[i]!='0'){
        sizes[i]=base[i]=line[i]-'0';total+=base[i];
        support|=Mask(1)<<i;basis.push_back(i);
    }
    m=basis.size();
    if(m>22)abort();
    common=__builtin_popcountll(support&(support>>(v-2))&((1ULL<<(v-2))-1));
    unsigned cuts[12]={};
    for(int j=0;j<m;j++){
        auto [x,y]=edges[basis[j]];
        cuts[x]|=1<<j;cuts[y]|=1<<j;
    }
    vector<unsigned> sep;
    unsigned group[24];for(int j=0;j<m;j++)group[j]=1<<j;
    unsigned z=0;
    for(int i=1;i<(1<<(v-1));i++){
        z^=cuts[1+__builtin_ctz(i)];
        int want=2+((i^(i>>1))&1);
        if(pc(z)>want)continue;
        for(unsigned j=z;j;j&=j-1)want-=base[basis[__builtin_ctz(j)]];
        if(want<0)continue;
        if(want)abort();
        if((i^(i>>1))&1)sep.push_back(z);
        else{
            if(pc(z)!=2)abort();
            for(unsigned j=z;j;j&=j-1)group[__builtin_ctz(j)]|=z;
        }
    }
    unsigned special=0,par=0;
    for(int j=0;j<m;j++)if(pc(group[j])>1&&__builtin_ctz(group[j])==j){
        inequalities.push_back(group[j]);par|=group[j];
    }
    set<unsigned> seen;
    for(auto x:sep){
        unsigned name=0;
        for(auto i=x;i;i&=i-1)name|=group[__builtin_ctz(i)];
        if(seen.insert(name).second)triples.push_back(x&~par);
    }
    special=par;for(auto x:triples)special|=x;
    int W=score();
    upper=0;need=999;
    for(auto& g:targets)if(g.score<=W&&(common==1||total<=g.limit)){
        upper=max(upper,common==1?999:g.limit);need=min(need,g.score);good.push_back(g);
    }
    if(good.empty())return;
    vector<int> perm;
    for(int b:{1,0})for(int j=0;j<m;j++)if(int((special>>j)&1)==b)perm.push_back(basis[j]);
    int len=1<<m;vector<U> a(len);
    U pair[2][12];
    for(int k=1;k<=v;k++){
        pair[0][k]=-power(t,v+1-k)*power(1+t,2*k-2);
        if(k>1)pair[1][k]=power(t,v-k)*power(1+t,2*k-3);
    }
    // Generate all subgraph partitions by reversible merges.
    unsigned comp[12];for(int i=0;i<v;i++)comp[i]=1<<i;
    auto rec=[&](auto&& self,int j,int S,int k)->void{
        if(!j){a[S]=pair[!(comp[0]&2)][k];return;}
        j--;self(self,j,S|(1<<j),k);
        auto [x,y]=edges[perm[j]];
        unsigned u=comp[x],w=comp[y];
        if(u==w){self(self,j,S,k);return;}
        for(unsigned q=u|w;q;q&=q-1)comp[__builtin_ctz(q)]=u|w;
        self(self,j,S,k-1);
        for(unsigned q=u;q;q&=q-1)comp[__builtin_ctz(q)]=u;
        for(unsigned q=w;q;q&=q-1)comp[__builtin_ctz(q)]=w;
    };
    rec(rec,m,0,v);
    for(int j=0;j<m;j++){
        int b=1<<j;
        for(int i=0;i<len;i+=2*b)for(int k=i;k<i+b;k++)a[k+b]=(a[k+b]-a[k])<<(5*base[perm[j]]);
    }
    solve(a.data(),len,perm.data(),m,0,0,total,W);
 }
};
int main(int argc,char**argv){
 v=stoi(argv[1]);if(v<3||v>11)return 2;
 for(int i=0;i<v;i++)for(int j=i+1;j<v;j++)if(i+j>1)edges.emplace_back(i,j);
 string line;
 ifstream f(argv[2]);
 while(getline(f,line)){
    istringstream row(line);int n,mirror,x,first=0,length=0,W=0;string name;
    row>>n>>name>>mirror;if(n!=v)continue;
    U coef=0,y=power(t,v)*power(1+t,v-1);
    while(row>>x){
        if(!length)first=x;
        if(length==1)W=v-1+first*x;
        length++;coef+=x*y;y*=t;
    }
    targets.push_back({name+"/"+to_string(mirror),coef*(-first),W,length+1});
 }
 int i=0;
 while(cin>>line){
    Test f;f.check(line);
    if(++i%1000==0)cerr<<i<<" "<<nodes<<endl;
 }
 cerr<<"end "<<i<<" "<<nodes<<endl;
}
