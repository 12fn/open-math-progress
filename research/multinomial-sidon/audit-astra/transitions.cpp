// Exercise the real possible() loop on each equal-sum support and nearby states.
#define SIDON_CHECKER_LIBRARY
#include "replay/check_upper.cpp"
#include <random>

using Pair=pair<int,int>;
static bool direct(const vector<Word>& v, const vector<int>& chosen) {
    set<Word> sums;
    for(int i:chosen)
        for(int j:chosen) if(i<=j && !sums.insert(v[i]+v[j]).second) return false;
    return true;
}
// Ground truth by ordinary subset enumeration. No prefix bounds used.
static bool reference(const vector<Word>& v,vector<int>& s,int lo,int hi,int c) {
    if(c==0) return direct(v,s);
    for(int x=lo;x<=hi-c;x++) {
        s.push_back(x);
        bool ok=reference(v,s,x+1,hi,c-1);
        s.pop_back();
        if(ok) return true;
    }
    return false;
}
int main() {
    mt19937 g(120259);
    for(int n=17;n<=20;n++) {
        auto v=universe(n);
        int N=v.size();
        Verifier tester(v);
        tester.bound={0,1,2,3,4};
        int yes=0,no=0;
        auto check=[&](vector<int> s,int end,int count) {
            require(direct(v,s),"bad seed");
            Word chosen=0;
            tester.selected.assign(N,0);
            for(int x:s) {
                require(end<=x && x<N,"bad index");
                tester.selected[x]=1;
                if(x<end+64) chosen|=Word(1)<<(x-end);
            }
            auto before=tester.selected;
            // Use the trivial b_j = j, with the recursive domain [0,x).
            bool expected=reference(v,s,0,end,count);
            bool got=tester.possible(count,end,chosen,count-1);
            require(got==expected,"recursive discrepancy");
            if(!got) require(before==tester.selected,"state leak");
            got ? ++yes : ++no;
        };
        map<Word,vector<Pair>> groups;
        int supports=0,far=0,at64=0,skipped=0,hits=0,drops=0;
        for(int hi=0;hi<N;hi++) for(int lo=0;lo<=hi;lo++)
            groups[v[hi]+v[lo]].emplace_back(lo,hi);
        for(auto& item:groups) {
            auto& pairs=item.second;
            for(auto [i,j]:pairs) for(auto [k,l]:pairs) if(i<k) {
                require(i<k && k<=l && l<j,"orientation");
                supports++;
                far+=(j-i>64);
                at64+=(j-i==64);
                vector<int> s{k,j};
                if(k!=l) s.push_back(l);
                // Some redundant quadruples already have a collision in the suffix.
                // Test the actual new collision even in these artificial states.
                auto probe=[&](const vector<int>& seed,bool expected) {
                    tester.selected.assign(N,0);
                    Word chosen=0;
                    for(int x:seed) {
                        tester.selected[x]=1;
                        if(x-i<=64) chosen|=Word(1)<<(x-i-1);
                    }
                    bool got=tester.possible(1,i+1,chosen,i);
                    require(got==expected,"one-step discrepancy");
                };
                probe(s,false); hits++;
                for(size_t p=0;p<s.size();p++) {
                    vector<int> t=s;
                    t.erase(t.begin()+p);
                    vector<int> u=t;
                    u.push_back(i);
                    probe(t,direct(v,u)); drops++;
                }
                if(!direct(v,s)) {skipped++;continue;}
                // This call starts at i, then tries lower candidates as needed.
                check(s,i+1,1);
                if(i>0) check(s,i+1,2);
            }
        }
        // Force multi-step failures as well as success returns. Small domains
        // are not very dense, so allow up to 4 choices out of the first 7.
        for(int rep=0;rep<3000;rep++) {
            int end=1+g()%7, count=1+g()%4;
            vector<int> seed;
            for(int tries=0;tries<9;tries++) {
                int x=end+g()%(N-end);
                if(find(seed.begin(),seed.end(),x)!=seed.end()) continue;
                seed.push_back(x);
                if(!direct(v,seed)) seed.pop_back();
            }
            check(seed,end,count);
        }
        cout<<"OK n="<<n<<" supports="<<supports<<" at64="<<at64<<" far="<<far
            <<" complete="<<hits<<" one_removed="<<drops<<" nonSidon_seeds="<<skipped
            <<" recursive_yes="<<yes<<" recursive_no="<<no<<endl;
    }
}
