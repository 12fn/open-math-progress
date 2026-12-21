#include <unordered_set>
#include <ctime>
// Start at a shortest cycle. Discover the rest in queue order.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Bits = unsigned;
constexpr int M=24;
int goal, s;
Bits nbr[M]; // adjacency in the partial graph
inline int first(Bits mask){assert(mask);return __builtin_ctz(mask);}
inline int sizeOf(Bits mask){return __builtin_popcount(mask);}
inline Bits bit(int u){return 1u<<u;}
void toggle(int u,int v){nbr[u]^=bit(v);nbr[v]^=bit(u);}
uint64_t nodes, raw;
using Code=array<Bits,M>;
struct Hash {
    size_t operator()(const Code& a)const{
        size_t h=1;
        for(auto x:a) h=(h^x)*1099511628211ULL;
        return h;
    }
};
unordered_set<Code,Hash> found;
// Ordered refinement by the multiset of neighbour colours. Individualize
// each vertex of a smallest nonsingleton cell in turn if necessary.
Code label(Code c,int count){
    int n=goal;
    unsigned keys[M];
    for(;;){
        for(int i=0;i<n;++i){
            Bits b=nbr[i];
            unsigned x=c[first(b)]; b&=b-1;
            unsigned y=c[first(b)]; b&=b-1;
            unsigned z=b?c[first(b)]:31;
            if(x>y)swap(x,y);
            if(y>z)swap(y,z);
            if(x>y)swap(x,y);
            keys[i]=((((c[i]*32+x)*32+y)*32+z)*32)+i;
        }
        sort(keys,keys+n);
        int k=0;
        for(int i=0;i<n;++i){
            if(i && (keys[i]>>5)!=(keys[i-1]>>5))++k;
            c[keys[i]&31]=k;
        }
        if(k+1==n){
            Code out{};
            for(int i=0;i<n;++i)
                for(Bits b=nbr[i];b;b&=b-1)
                    out[c[i]]|=bit(c[first(b)]);
            return out;
        }
        if(k+1==count)break;
        count=k+1;
    }
    int start=-1, len=n+1;
    for(int i=0,j;i<n;i=j){
        for(j=i+1;j<n && (keys[j]>>5)==(keys[i]>>5);++j){}
        if(j-i>1 && j-i<len){start=i;len=j-i;}
    }
    Code best{};
    for(int i=start;i<start+len;++i){
        Code next=c;
        next[keys[i]&31]=count;
        Code form=label(next,count+1);
        if(i==start || form<best)best=form;
    }
    return best;
}
void finish(){
    raw++;
    found.insert(label(Code{},1));
}
Bits farEnough(int u,Bits waiting){
    Bits seen=bit(u),layer=seen;
    for(int k=0;k<s-2 && (waiting & ~seen);++k){
        Bits next=0;
        for(Bits t=layer;t;t&=t-1) next |= nbr[first(t)];
        layer=next & ~seen;
        seen |= layer;
    }
    return waiting & ~seen;
}
// Third argument is the mask of pending vertices with remaining capacity.
// Mark the second of two fresh siblings to require nondecreasing final degrees.
void visit(int u,int n,Bits open,Bits second){
    nodes++;
    if(u==n){
        if(n==goal)finish();
        return;
    }
    int d=sizeOf(nbr[u]);
    int minDeg=(second & bit(u))? sizeOf(nbr[u-1]):2;
    if(d==3){visit(u+1,n,open,second);return;}
    open &= ~bit(u);
    // Choose zero, one or two later discoveries and zero, one or two
    // previously discovered forward neighbours, subject to degree.
    if(d>=minDeg)visit(u+1,n,open,second);
    if(n<goal){
        toggle(u,n);
        if(d+1>=minDeg)visit(u+1,n+1,open|bit(n),second);
        if(d==1 && n+1<goal){
            toggle(u,n+1);
            visit(u+1,n+2,open|bit(n)|bit(n+1),second|bit(n+1));
            toggle(u,n+1);
        }
        toggle(u,n);
    }
    for(Bits a=farEnough(u,open);a;a&=a-1){
        int v=first(a);
        toggle(u,v);
        Bits remaining=sizeOf(nbr[v])==3?open^bit(v):open;
        if(d+1>=minDeg)visit(u+1,n,remaining,second);
        if(d==1){
            if(n<goal){
                toggle(u,n);
                visit(u+1,n+1,remaining|bit(n),second);
                toggle(u,n);
            }
            for(Bits b=farEnough(u,a&(a-1));b;b&=b-1){
                int w=first(b);
                toggle(u,w);
                visit(u+1,n,sizeOf(nbr[w])==3?remaining^bit(w):remaining,second);
                toggle(u,w);
            }
        }
        toggle(u,v);
    }
}
bool seed(Bits x){
    Bits rev=0;
    for(int i=0;i<s;++i)rev=2*rev+((x>>i)&1);
    for(Bits y:{x,rev}){
        for(int i=0;i<s;++i){
            if(y<x)return false;
            y=(y>>1)|((y&1)<<(s-1));
        }
    }
    return true;
}
void run(){
    for(int i=0;i<s;++i)toggle(i,(i+1)%s);
    for(Bits x=0;x<bit(s);++x)if(sizeOf(x)<=goal-s && seed(x)){
        int n=s;
        for(Bits t=x;t;t&=t-1)toggle(first(t),n++);
        visit(s,n,bit(n)-bit(s),0);
        n=s;
        for(Bits t=x;t;t&=t-1)toggle(first(t),n++);
    }
    for(int i=0;i<s;++i)toggle(i,(i+1)%s);
}

constexpr int P=1000003;
using ll=long long;
int inverse(int x){
    ll y=1,a=x;
    for(int e=P-2;e;e/=2){
        if(e&1)y=y*a%P;
        a=a*a%P;
    }
    return int(y);
}
int centered(int x){return x>P/2?x-P:x;}
bool nut(const Code &g,int &cof,vector<int>& vec){
    const int m=goal-1;
    // Gauss-Jordan on [B | b] for the last principal deletion.
    int a[M][M]{};
    for(int i=0;i<m;++i)for(int j=0;j<=m;++j)
        a[i][j]=(g[i]>>j)&1;
    int det=1;
    for(int j=0;j<m;++j){
        int r=j;
        while(r<m && !a[r][j])++r;
        if(r==m)return false;
        if(r!=j){swap(a[j],a[r]);det=P-det;}
        det=ll(det)*a[j][j]%P;
        int inv=inverse(a[j][j]);
        for(int k=j;k<=m;++k)a[j][k]=ll(a[j][k])*inv%P;
        for(int i=0;i<m;++i)if(i!=j && a[i][j]){
            int f=P-a[i][j];
            for(int k=j;k<=m;++k)a[i][k]=(a[i][k]+ll(f)*a[j][k])%P;
        }
    }
    int sum=0;
    for(Bits q=g[m];q;q&=q-1)sum+=a[first(q)][m];
    if(sum%P)return false;
    cof=centered(det);
    vec.assign(goal,cof);
    int common=abs(cof);
    for(int i=0;i<m;++i){
        if(!a[i][m])return false;
        vec[i]=centered(ll(P-det)*a[i][m]%P);
        common=gcd(common,vec[i]);
    }
    if(vec.back()<0)common=-common;
    for(auto& x:vec)x/=common;
    for(int i=0;i<=m;++i){
        int total=0;
        for(Bits q=g[i];q;q&=q-1)total+=vec[first(q)];
        assert(!total);
    }
    return true;
}
string g6(const Code &g){
    string out(1,char(63+goal));
    int x=0,k=0;
    for(int j=1;j<goal;++j)for(int i=0;i<j;++i){
        x=2*x+((g[i]>>j)&1);
        if(++k==6){out+=char(63+x);k=x=0;}
    }
    if(k)out+=char(63+(x<<(6-k)));
    return out;
}
int main(int argc,char **argv){
    if(argc!=2 || (goal=atoi(argv[1]))<21 || goal>24)return 2;
    for(int i=2;i*i<=P;++i)assert(P%i);
    for(s=8;s<=goal;++s){
        nodes=raw=0;
        found.clear();
        run();
        cerr<<"order "<<goal<<" girth "<<s<<" search nodes "<<nodes<<" traversals "<<raw
            <<" classes "<<found.size()<<" cumulative cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
        vector<Code> list(found.begin(),found.end());
        sort(list.begin(),list.end());
        for(const auto &g:list){
            int t=0, d;
            vector<int> vec;
            for(auto row:g)t+=sizeOf(row)==3;
            cout<<g6(g)<<' '<<s<<' '<<t;
            if(nut(g,d,vec)){
                cout<<' '<<d;
                for(int x:vec)cout<<' '<<x;
            }
            cout<<'\n';
        }
    }
    return !cout.flush();
}
