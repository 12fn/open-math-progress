// Finite refutation search for the nonempty-core FOT problem.
// Atoms numbered [0,n) mean a fresh member of a core, n means neutral.
// Named ground points are numbered from n+1.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using M = uint64_t;
int size_of(M x){return popcount(x);}
M low(M x){return x&-x;}
M bit_of(int i){assert(0<=i&&i<64);return M(1)<<i;}
const int N=8;
int n, d[N],prefix;
long long nodes,cap,depths[64];
struct Edge{int i; M p;};
vector<Edge> edges;
struct State{
    int end;
    M core[N+1];
    M names() const {return (bit_of(end)-bit_of(n+1));}
    M outside(int k) const {
        M z=0;
        for(int i=0;i<k;i++)z|=core[i]|bit_of(i);
        return z;
    }
    // meet all observed edges that don't already meet X_i
    vector<M> needs[N];
    vector<M> generators[N];
    M allowed[N];
    M seen[N];
    bool ok(int i,M p)const{
        // the first j parts for j<=prefix are closed
        if(i>=prefix && size_of(p&outside(prefix))<prefix)return false;
        return true;
    }
    void hit(int i,M p,M available){
        M choice=0;
        int best=100;
        for(M m:needs[i])if(!(m&p)){
            int sz=size_of(m&available);
            if(!sz)return;
            if(sz<best){best=sz;choice=m&available;}
        }
        if(!choice){
            if(size_of(p)<d[i]||ok(i,p))generators[i].push_back(p);
            return;
        }
        if(size_of(p)==d[i])return;
        while(choice){
            M b=low(choice);
            choice-=b;
            available-=b;
            hit(i,p|b,available);
        }
    }
    void build(){
        for(int i=0;i<n;i++){
            allowed[i]=(i<prefix ? outside(i) : (bit_of(end)-1)&~(core[i]|bit_of(i)));
            seen[i]=0;
            for(auto [j,p]:edges) {
                if(i==j) { seen[i]|=p; continue; }
                if(!(p&core[i]))needs[i].push_back((p|core[j]|bit_of(j))&allowed[i]);
            }
            hit(i,0,allowed[i]);
        }
    }
    // At least one of these parts must have an edge disjoint from query.
    M query=0, parts=0;
    int score=100000000;
    void test(M s){
        int r=size_of(s)+1;
        pair<int,int> q[N];int count=0;
        for(int i=0;i<n;i++){
            if(core[i]&s){r--;continue;}
            if(!(seen[i]&s)&&seen[i])continue;
            bool already=false;
            for(auto [j,p]:edges)if(i==j&&!(p&s)){already=true;break;}
            if(already)continue;
            int val=0;
            for(M p:generators[i]) if(!(p&s)){
                int free=d[i]-size_of(p);
                val+=free==0?1:free==1?20:free==2?250:3000;
                if(val>=score)break;
            }
            if(!val)r--;
            else q[count++]={val,i};
        }
        if(r<=0){score=0;return;}
        if(count<r || score<=1)return;
        int v=0; M a=0;
        for(int j=0;j<r;j++){
            for(int k=j+1;k<count;k++)if(q[k]<q[j])swap(q[k],q[j]);
            v+=q[j].first;
            a|=bit_of(q[j].second);
            if(v>=score)return;
        }
        query=s;parts=a;score=v;
    }
    void enumerate(M s,M left,int room){
        test(s);
        while(room>0&&left&&score){
            M b=low(left);left-=b;
            enumerate(s|b,left,room-1);
        }
    }

    int contact=-1;
    // For any part j and a set S of s named points
    // (empty or a singleton here), if d_j+s+1 other parts all intersect X_j
    // only on edges hitting S, then their union is covered by P_j and S.
    // For s=0 demand contact by at least one among every d_j+1 others.
    bool demand(){
        int rating=score;
        for(int j=prefix;j<n;j++){
            for(int h=n;h<end;h++){ M s=h==n?0:bit_of(h);
                int need=d[j]+size_of(s)+1;
                pair<int,int> q[N];int c=0;
                for(int i=0;i<n;i++)if(i!=j){
                    bool witness=false;
                    for(auto [k,p]:edges)if(k==i&&(p&core[j])&&!(p&s)){witness=true;break;}
                    if(witness)continue;
                    int val=0;
                    if(i>=prefix&&!(core[i]&s)) for(M p:generators[i]) if(!(p&s)){
                        int r=d[i]-size_of(p);
                        if(p&(core[j]|bit_of(j)))val+=r==0?1:r==1?16:r==2?200:3000;
                        else if(r>0 && size_of(p&outside(prefix))+r-1>=prefix)
                            val+=(1+size_of(core[j]&~s))*(r==1?1:r==2?16:200);
                    }
                    q[c++]={val,i};
                }
                if(c>=need){
                    int v=0;M a=0;
                    for(int k=0;k<need;k++){
                        for(int l=k+1;l<c;l++)if(q[l]<q[k])swap(q[k],q[l]);
                        v+=q[k].first;
                        if(q[k].first)a|=bit_of(q[k].second);
                    }
                    if(!v)return false;
                    if(v<rating){query=s;parts=a;rating=v;contact=j;}
                }

            }
        }
        return true;
    }
    void solve();
    void expand(int i,M p,int fresh,int added,M left){
        if(size_of(p)==d[i]){
            // repeated fresh symbols are named here as well
            if(i>=prefix && size_of(p&outside(prefix)) + added < prefix)return;
            if(contact>=0 && !(core[contact]&p))return;
            edges.push_back({i,p});
            State next;
            next.end=end+fresh;
            for(int j=0;j<=n;j++)next.core[j]=core[j];
            next.solve();
            edges.pop_back();
            return;
        }
        while(left){
            M b=low(left);left-=b;
            int j=countr_zero(b);
            if(j<=n){
                M x=bit_of(end+fresh);core[j]|=x;
                expand(i,p|x,fresh+1,added,left|b);
                core[j]^=x;
            }else expand(i,p|b,fresh,added,left);
        }
    }
};
void State::solve(){
    if(++nodes>cap)throw 1;
    assert(edges.size()<64);
    depths[edges.size()]++;
    assert(end<64);
    build();
    for(int i=0;i<n;i++)if(generators[i].empty())return;

    for(auto [i,p]:edges){test(p);if(!score)return;}
    enumerate(0,names(),min(n-1,end>15?3:5));
    if(!parts && score)enumerate(0,names(),n-1);
    if(!score)return;
    if(!demand())return;
    if(!parts){cerr<<"EXAMPLE or search exhausted\n";throw 2;}
    for(int i=0;i<n;i++)if(parts&bit_of(i)){
        if(contact>=0){
            needs[i].push_back(core[contact]|bit_of(contact));
            generators[i].clear();
            hit(i,0,allowed[i]);
        }
        for(M g:generators[i])if(!(g&query)){
            M old=g&names();
            M newly=g^old;
            int f=0;
            for(M z=newly;z;z-=low(z)){
                M x=bit_of(end+f++);
                core[countr_zero(z)]|=x;
                old|=x;
            }
            expand(i,old,f,0,allowed[i]&~(query|old));
            f=0;
            for(M z=newly;z;z-=low(z))core[countr_zero(z)]^=bit_of(end+f++);
        }
    }
}
int main(int argc,char**argv){
    assert(argc>=3);
    string profile=argv[1];n=profile.size();assert(n<=N);
    cap=atoll(argv[2]);
    for(int i=0;i<n;i++){d[i]=profile[i]-'0';assert(d[i]>=0&&d[i]<n);}
    while(prefix<n&&d[prefix]==prefix)prefix++;
    State root{};root.end=n+1;
    // Later parts have to cover the closed prefix.
    for(int i=prefix;i<n;i++)if(d[i]<prefix){
        cout<<profile<<" CLOSED by prefix of size "<<prefix<<endl;
        return 0;
    }
    string status="PROVED";
    try{root.solve();}catch(int e){status=e==1?"CAPPED":"OPEN";}
    cout<<profile<<" "<<status<<" "<<nodes<<" depth counts";
    for(int i=0;i<64;i++)if(depths[i])cout<<" "<<depths[i];
    cout<<endl;
    return status!="PROVED";
}
