// Check that the prefix generator's early break does not lose solutions.
// Reuse its minimum-height table, count tails by memoization, try ALL delays
// in the alphabet even after finding one that cannot work. No extension step.
#define RECOUNT_ONLY
#include "ordered.cpp"
#include <unordered_map>
#include <limits>

struct Count {
    const Search &data;
    unordered_map<uint64_t,uint64_t> cache;
    explicit Count(const Search &s) : data(s) {}
    uint64_t operator()(int left,int state,int budget) {
        if(!left) return budget>=1;
        int slot=left*data.N+state;
        if(data.table[slot]>budget) return 0;
        uint64_t key=uint64_t(slot)*128+budget;
        auto it=cache.find(key);
        if(it!=cache.end()) return it->second;
        uint64_t total=0;
        for(int i=0;i<data.w;i++) {
            if(!(left/data.place[i]%data.base)) continue;
            for(int t=data.states[state][i];t<budget;t++) {
                auto n=(*this)(left-data.place[i],data.go[state][i][min(t,data.k+1)],budget-t);
                if(n>numeric_limits<uint64_t>::max()-total) throw overflow_error("count");
                total+=n;
            }
        }
        cache.emplace(key,total);
        return total;
    }
};
int main(int argc,char**argv) {
    if(argc!=4) return 1;
    int k=stoi(argv[1]),m=stoi(argv[2]),w=stoi(argv[3]);
    if((k!=4 && k!=6)||m<1||m>12||w<k||w>10) return 1;
    Search search(k,m,w);
    Count count(search);
    int top=m*(((k+1)*(k+1)+1)/2)-1;
    if(top>=128) return 1;
    for(int h=search.height();h<=top;++h) {
        uint64_t total=count(search.place[w]-1,0,h);
        cout<<k<<' '<<m<<' '<<w<<' '<<h<<' '<<total<<endl;
    }
}
