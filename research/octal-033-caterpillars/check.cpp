// Standalone verification of a byte stream on stdin. No interval
// representation or tree-specific move criterion is used in the solver.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using Mask = std::uint64_t;
using namespace std;

[[noreturn]] void fail(const string& reason) {
    cerr<<"REJECT "<<reason<<'\n';
    exit(1);
}
Mask bit(int i) { return Mask{1}<<i; }
array<Mask,64> adj{};
vector<Mask> deletions;
void addEdge(int a,int b) {
    adj[a]|=bit(b);
    adj[b]|=bit(a);
    deletions.push_back(bit(a)|bit(b));
}
bool allowedRemainder(Mask left) {
    if(!left) return true;
    Mask todo=left & -left, reached=todo;
    while(todo) {
        int a=countr_zero(todo);
        todo &= todo-1;
        Mask next=adj[a]&left&~reached;
        reached |= next;
        if(reached==left) return true;
        todo |= next;
    }
    return reached==left;
}
unordered_map<Mask,int> exact;
int solve(Mask s) {
    auto it=exact.find(s);
    if(it!=exact.end()) return it->second;
    bool seen[65]={};
    for(Mask d:deletions)
        if((s&d)==d && allowedRemainder(s^d)) seen[solve(s^d)]=true;
    int g=0;
    while(g<=64 && seen[g]) ++g;
    if(g>64) fail("unexpected mex overflow");
    exact.emplace(s,g);
    return g;
}
int main(int argc,char**argv) {
    if(argc!=2) fail("expected target 12, 13 or 14");
    int want, path;
    vector<int> parents;
    if(string(argv[1])=="12") {
        want=12; path=25;
        parents={0,1,2,3,4,5,6,7,8,9,10,12,14,16,20,22,24};
    } else if(string(argv[1])=="13") {
        want=13; path=30;
        parents={2,3,7,9,10,11,13,14,15,16,17,18,19,20,22,24,26};
    } else if(string(argv[1])=="14") {
        want=14; path=33;
        parents={2,3,4,6,9,10,11,12,13,16,17,18,19,20,21,23,25,27,29};
    } else fail("unknown target");
    int n=path+int(parents.size());
    for(int a=0;a<n;++a) deletions.push_back(bit(a));
    for(int i=1;i<path;++i) addEdge(i-1,i);
    for(int j=0;j<int(parents.size());++j) addEdge(path+j,parents[j]);
    Mask all=bit(n)-1;
    if(!allowedRemainder(all)) fail("bad graph");
    int result=solve(all);
    if(result!=want) fail("wrong root Grundy value");
    vector<Mask> positions;
    for(auto &entry:exact) positions.push_back(entry.first);
    sort(positions.begin(),positions.end());
    size_t i=0;
    for(auto s:positions) {
        int x=getchar();
        if(x==EOF) fail("truncated table");
        if(x!=exact.at(s)) fail("wrong byte "+to_string(i)+" at mask "+to_string(s)+
                " (expected "+to_string(exact.at(s))+", got "+to_string(x)+")");
        ++i;
    }
    if(getchar()!=EOF || ferror(stdin)) fail("trailing bytes or read error");
    cout<<"PASS  G="<<result<<"  vertices="<<n<<"  positions including empty="<<i<<'\n';
    for(Mask d:deletions) if(allowedRemainder(all^d)) {
        cout<<"remove";
        for(int j=0;j<n;++j) if(d&bit(j)) cout<<" "<<j;
        cout<<" -> "<<exact.at(all^d)<<'\n';
    }
}
