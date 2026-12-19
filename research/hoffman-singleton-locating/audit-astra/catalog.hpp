#include <bits/stdc++.h>
using namespace std;
using Set = uint64_t;
constexpr Set bit(int v){return 1ULL<<v;}
constexpr Set all=bit(50)-1;
Set adj[50];
int sizeOf(Set s){return __builtin_popcountll(s);}
int low(Set s){assert(s);return __builtin_ctzll(s);}
void graph(){
    ifstream f("graph.txt");
    int v,u;
    for(int i=0;i<175;++i){
        if(!(f>>v>>u)) abort();
        assert(v>=0 && v<u && u<50 && !(adj[v]&bit(u)));
        adj[v]|=bit(u);
        adj[u]|=bit(v);
    }
    for(auto a:adj)assert(sizeOf(a)==7);
}
struct Color{Set c,m;};
map<pair<int,int>,vector<Color>> sets;
void grow(Set s,Set undominated,int lower){
    for(Set todo=undominated & (all<<lower); todo; todo&=todo-1){
        int v=low(todo);
        Set t=s|bit(v),m=undominated & ~(bit(v)|adj[v]);
        sets[{sizeOf(t),sizeOf(m)}].push_back({t,m});
        grow(t,m,v+1);
    }
}
