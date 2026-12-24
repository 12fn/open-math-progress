// Deterministic finite automata on columns of five binary digits, low bits first.
// State zero is initial. Every word is read, including the empty word.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;

using Row = array<int,32>;
struct State { Row next; int accept; };
struct DFA : vector<State> {
    using vector<State>::vector;
    void reduce();
    bool empty_language() const {
        // All constructed states are reachable.
        for(auto &s:*this) if(s.accept) return false;
        return true;
    }
};
struct Hash {
    size_t operator()(const array<int,33>& row) const {
        size_t h=0;
        for(int v:row) h=(h^v)*1099511628211ULL;
        return h;
    }
};
void DFA::reduce(){
    // Refine by the output and all successor classes until stable.
    assert(size()<10000000);
    int n=size();
    vector<int> cls(n),tmp(n);
    int count=1;
    while(true){
        unordered_map<array<int,33>,int,Hash> table;
        table.reserve(n);
        for(int i=0;i<n;i++){
            array<int,33> key;
            key[32]=at(i).accept;
            for(int j=0;j<32;j++) key[j]=cls[at(i).next[j]];
            tmp[i]=table.emplace(key,int(table.size())).first->second;
        }
        cls.swap(tmp);
        if(int(table.size())==count) break;
        count=table.size();
    }
    DFA out(count);
    for(int i=0;i<n;i++){
        State &s=out[cls[i]];
        s.accept=at(i).accept;
        for(int j=0;j<32;j++) s.next[j]=cls[at(i).next[j]];
    }
    // Check the quotient map. Minimization is only a speedup.
    assert(cls[0]==0);
    for(int i=0;i<n;i++){
        assert(at(i).accept==out[cls[i]].accept);
        for(int j=0;j<32;j++)
            assert(cls[at(i).next[j]]==out[cls[i]].next[j]);
    }
    swap(out);
}

// Enumerate just the reachable states, keyed by an integer.
template<class Final,class Step>
DFA build(long long start,Final final,Step step){
    vector<long long> keys{start};
    unordered_map<long long,int> index{{start,0}};
    DFA res;
    for(size_t i=0;i<keys.size();i++){
        auto x=keys[i];
        State s;
        s.accept=final(x);
        for(int j=0;j<32;j++){
            long long y=step(x,j);
            assert(keys.size()<10000000);
            auto entry=index.emplace(y,int(keys.size()));
            if(entry.second)keys.push_back(y);
            s.next[j]=entry.first->second;
        }
        res.push_back(s);
    }
    res.reduce();
    return res;
}
DFA constant(bool b){return DFA{State{{},int(b)}};}
DFA operator!(DFA f){for(auto &s:f)s.accept=!s.accept;return f;}
DFA product(const DFA &f,const DFA &g,char op){
    long long m=g.size();
    return build(0,[&](long long x){
        bool a=f[x/m].accept,b=g[x%m].accept;
        return op=='&'?a&&b:op=='|'?a||b:a!=b;
    },[&](long long x,int j){return f[x/m].next[j]*m+g[x%m].next[j];});
}
DFA operator&&(const DFA &f,const DFA &g){return product(f,g,'&');}
DFA operator||(const DFA &f,const DFA &g){return product(f,g,'|');}

struct Linear {
    array<int,5> coeff{};
    int offset;
    Linear(int c):offset(c){}
    int digit(int j) const {
        int v=0;
        for(int i=0;i<5;i++)if(j&(1<<i))v+=coeff[i];
        return v;
    }
};
Linear var(int i){Linear v=0; v.coeff[i]=1;return v;}
Linear operator+(Linear x,Linear y){
    x.offset+=y.offset;
    for(int i=0;i<5;i++) x.coeff[i]+=y.coeff[i];
    return x;
}
Linear operator-(Linear x,Linear y){
    x.offset-=y.offset;
    for(int i=0;i<5;i++) x.coeff[i]-=y.coeff[i];
    return x;
}
DFA operator<=(Linear x,Linear y){
    Linear t=x-y;
    return build(-t.offset,[](int b){return b>=0;},[&](int b,int j){
        int s=b-t.digit(j);
        return s>=0?s/2:(s-1)/2;
    });
}
DFA operator==(Linear x,Linear y){return (x<=y)&&(y<=x);}
DFA operator<(Linear x,Linear y){return x+1<=y;}
DFA even(Linear t){
    return build(2,[&](int i){return i==0||(i==2&&t.offset%2==0);},[&](int i,int j){
        return i==2?abs(t.digit(j)+t.offset)%2:i;
    });
}

using V=array<int,4>;
// p[i] is the original variable supplying input i. Optionally replace
// original variable j by k (wrap) or by its predecessor (borrow).
DFA substitute(const DFA &f,V p,int j=-1,bool wrap=false){
    Row perm{};
    for(int z=0;z<32;z++){
        perm[z]=z&16;
        for(int i=0;i<4;i++){
            int source=wrap&&p[i]==j?4:p[i];
            perm[z]|=((z>>source)&1)<<i;
        }
    }
    return build(j>=0&&!wrap,[&](int x){return x%2==0&&f[x/2].accept;},
        [&](int x,int z){
            int bit=x%2?(1<<j):0;
            int borrow=bit!=0&&(z&bit)==0;
            return 2*f[x/2].next[perm[z^bit]]+borrow;
        });
}
