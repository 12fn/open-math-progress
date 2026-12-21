// Reconstruct from the eight place rows. Produce a solution at a given budget,
// or a forest of refutations, one per affordable balanced pattern matrix.
#include <algorithm>
#include <utility>
#include <string>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

constexpr int full = (1<<14)-1;
int bits(int u) {return __builtin_popcount(unsigned(u));}
struct Pattern { int price, home; };
vector<Pattern> domain[8];
int row[8], forcedH[8], forcedA[8];
int order[8]={3,6,4,7,5,0,2,1};
int suffixMin[9], limit;
int visits[9], trees[26], nodes[26], leftAtRoot;
int dates[8][8];
struct Move { int first, second, cost; };
vector<Move> options[28];
int busy[8];
pair<int,int> sides[28];
string tree;
ofstream output;
const string codes="ABCDEFGHIJKLMNOPQRSTUVWXYZab";

bool allocate(int pending, int left) {
    ++nodes[leftAtRoot];
    if(!pending) return true;
    int label=-1, best=1000;
    // Choose a pair with few affordable double fixtures
    for(int k=0;k<28;k++) if(pending>>k&1) {
        auto [i,j]=sides[k];
        int used=busy[i]|busy[j], count=0;
        for(auto m:options[k]) {
            if(m.cost>left) break;
            if(!(used & (m.first|m.second)) && ++count>=best) break;
        }
        if(count<best) {
            label=k;
            best=count;
            if(!count) break;
        }
    }
    tree+=codes[label];
    auto [i,j]=sides[label];
    for(auto m:options[label]) {
        if(m.cost>left) break;
        int blocked=m.first|m.second;
        if((busy[i]|busy[j])&blocked) continue;
        busy[i]|=blocked; busy[j]|=blocked;
        dates[i][j]=__builtin_ctz(unsigned(m.first));
        dates[j][i]=__builtin_ctz(unsigned(m.second));
        if(allocate(pending^(1<<label),left-m.cost)) return true;
        busy[i]^=blocked; busy[j]^=blocked;
    }
    return false;
}

bool test(int left) {
    leftAtRoot=left;
    ++trees[left];
    int k=0;
    for(int i=0;i<8;i++) for(int j=i+1;j<8;j++) {
        sides[k]={i,j};
        auto &v=options[k++]; v.clear();
        int x=row[i]&~row[j], y=row[j]&~row[i];
        for(int s=x;s;s&=s-1) for(int t=y;t;t&=t-1) {
            int c=max(0,4-abs(__builtin_ctz(unsigned(s))-__builtin_ctz(unsigned(t))));
            if(c<=left) v.push_back({s&-s,t&-t,c});
        }
        stable_sort(v.begin(),v.end(),[](Move a,Move b){return a.cost<b.cost;});
    }
    tree.clear();
    if(allocate((1<<28)-1,left)) return true;
    if(limit!=15) return false;
    for(int i:row) output<<i<<' ';
    output<<tree<<'\n';
    return false;
}
bool patterns(int d,int left,int* counts) {
    visits[d]++;
    if(d==8) return test(left);
    int team=order[d], need=0,ban=0;
    for(int s=0;s<14;s++) {
        int low=counts[s],high=counts[s]+8-d;
        for(int e=d+1;e<8;e++) {
            low+=(forcedH[order[e]]>>s)&1;
            high-=(forcedA[order[e]]>>s)&1;
        }
        if(low>4 || high<4) return false;
        if(low==4) ban|=1<<s;
        if(high==4) need|=1<<s;
    }
    for(auto [cost,r]:domain[team]) {
        if(cost+suffixMin[d+1]>left) break;
        if((r&ban) || (need&~r)) continue;
        bool ok=true;
        for(int e=0;e<d;e++) if(r==row[order[e]]) ok=false;
        if(!ok) continue;
        row[team]=r;
        int nxt[14];
        for(int s=0;s<14;s++) nxt[s]=counts[s]+((r>>s)&1);
        if(patterns(d+1,left-cost,nxt)) return true;
    }
    return false;
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    limit=atoi(argv[1])+6;
    if(limit!=15 && limit!=16) return 2;
    if(limit==15) {output.open(argv[2]); assert(output);}
    ifstream input("places.txt");
    for(int i=0;i<8;i++) {
        string a; input>>a; assert(a.size()==14);
        for(int s=0;s<14;s++) {
            if(a[s]=='H') forcedH[i]|=1<<s;
            if(a[s]=='A') forcedA[i]|=1<<s;
        }
    }
    for(int s=0;s<14;s++){
        int h=0,a=0,b=1<<s;
        for(int i=0;i<8;i++) {h+=!!(forcedH[i]&b); a+=!!(forcedA[i]&b);}
        for(int i=0;i<8;i++) {
            if(h==4 && !(forcedH[i]&b)) forcedA[i]|=b;
            if(a==4 && !(forcedA[i]&b)) forcedH[i]|=b;
        }
    }
    for(int d=7;d>=0;--d) {
        int i=order[d];
        for(int r=0;r<=full;r++){
            if(bits(r)!=7 || (r&forcedA[i]) || (~r&forcedH[i])) continue;
            int eq=(~(r^(r>>1)))&(full>>1);
            domain[i].push_back({bits(eq)+bits(eq&(eq>>1)),r});
        }
        stable_sort(domain[i].begin(),domain[i].end(),[](Pattern a, Pattern b){return a.price<b.price;});
        suffixMin[d]=suffixMin[d+1]+domain[i][0].price;
    }
    int zero[14]={};
    bool yes=patterns(0,limit,zero);
    cerr<<"visited by depth:";
    for(int n:visits) cerr<<' '<<n;
    cerr<<'\n';
    for(int i=0;i<=limit;i++) if(trees[i]) cerr<<"left "<<i<<" matrices "<<trees[i]<<" nodes "<<nodes[i]<<'\n';
    if(yes){
        cerr<<"found, remaining SE1 allowance before pair search "<<leftAtRoot<<'\n';
        if(limit!=16) return 3;
        ofstream sol(argv[2]);
        for(int s=0;s<14;s++){
            for(int i=0;i<8;i++) for(int j=0;j<8;j++) if(i!=j && dates[i][j]==s) sol<<i<<j<<" ";
            sol<<'\n';
        }
        if(!sol) return 4;
    }else if(limit!=15 || !output) return 5;
}
