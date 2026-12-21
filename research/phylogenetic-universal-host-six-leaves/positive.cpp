// Standalone proof check for starred order-19 hosts. No input from
// the heuristic other than a proposed tree. See proof.md for the invariant.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Set = unsigned;
constexpr Set all = (1u << 19) - 1;
int count(Set x) { return __builtin_popcount(x); }

struct Vertex { Set p,q,r; };
struct Rule {
    Set red,blue;
    Set within;  // host directions in which this fork may be used
};
struct Facts {
    uint64_t place[3]{}; // possible roles in three-pair patterns
    Set forced{};       // from two colours alone
    Set must{};         // strengthened recursively
    bool dead=false;
};
struct Proof {
    vector<Vertex> vertices;
    vector<Set> directions;
    vector<Rule> rules;
    vector<Facts> table;
    int leaf=0;
    static void require(bool p) {
        if(!p) throw runtime_error("malformed or unsupported positive input");
    }
    Set read(const string& s,size_t& i) {
        char c=s.at(i++);
        if(c=='x'){
            require(leaf<19); return 1u<<leaf++;
        }
        require(c=='(');
        Set x=read(s,i);
        Set y=read(s,i);
        require(s.at(i++)==')');
        vertices.push_back({x,y,all^(x|y)});
        return x|y;
    }
    explicit Proof(const string& word):table(all+1) {
        size_t i=1;
        require(word.at(0)=='(');
        Set a=read(word,i);
        Set b=read(word,i);
        Set c=read(word,i);
        require(leaf==19 && word.at(i)==')' && i+1==word.size());
        vertices.push_back({a,b,c});
        // Record both orientations of each cut, in consecutive positions.
        for(auto v: vertices)for(Set x:{v.p,v.q,v.r}) {
            if(count(x)>=3 && count(x)<=9) {
                directions.push_back(x);
                directions.push_back(all^x);
            }
        }
        require(directions.size()<=32);
        unsigned pos=0;
        for(auto v:vertices) {
            Set p[3]={v.p,v.q,v.r};
            if(min({count(p[0]),count(p[1]),count(p[2])})>=2) {
                sort(p,p+3);
                do {
                    require(pos<64);
                    for(int k=0;k<3;k++)
                        for(Set s=0;s<=all;s++)if(count(s&p[k])>=2)
                            table[s].place[k] |= uint64_t(1)<<pos;
                    ++pos;
                } while(next_permutation(p,p+3));
            }
            for(int k=0;k<3;k++) {
                Set x=p[k],y=p[(k+1)%3],m=0;
                if(count(x|y)<3)continue;
                for(size_t j=0;j<directions.size();j++)
                    if(((x|y)&directions[j])==(x|y))m |= 1u<<j;
                if(m)rules.push_back({x,y,m});
            }
        }
        for(auto t:rules)
            for(Set s=0;s<=all;s++) {
                int r=count(s&t.red),b=count(s&t.blue);
                if(r>=2 && b>=2 && r+b>=5)table[s].forced |= t.within;
            }
    }
    // If two different branches form a root fork in the opponent,
    // we can already read off triples by looking at their colours.
    Set span(Set a,Set b) const {
        Set answer=0;
        for(auto t:rules) {
            if((t.within & ~answer)==0) continue;
            if( ((a&t.red) && count(b&t.blue)>=2) ||
                ((b&t.red) && count(a&t.blue)>=2) ||
                ((a&t.blue) && count(b&t.red)>=2) ||
                ((b&t.blue) && count(a&t.red)>=2) ) answer |= t.within;
        }
        return answer;
    }
    static Set reverse(Set m) {return ((m&0x55555555u)<<1)|((m&0xaaaaaaaau)>>1);}

    bool threePairs(Set a,Set b,Set c) const {
        return table[a].place[0] & table[b].place[1] & table[c].place[2];
    }

    // In an avoiding opponent, any branch on s must satisfy this entry.
    void derive(Set s) {
        Set rest=all^s;
        Facts& out=table[s];
        if(count(s)==1)return;
        if(out.forced & reverse(table[rest].forced)){out.dead=true;return;}
        out.dead=true;
        // Children are proper submasks and hence already processed.
        Set low=s&-s;
        for(Set a=(s-1)&s;a;a=(a-1)&s) {
            if(!(a&low))continue;
            Set b=s^a;
            if(table[a].dead || table[b].dead || threePairs(a,b,rest))continue;
            Set left=reverse(table[a].must),right=reverse(table[b].must);
            if(left & table[b].must)continue;
            Set result=out.forced | table[a].must | table[b].must | span(a,b);
            if(result & reverse(table[rest].forced))continue;
            if(left && (left & span(b,rest)))continue;
            if(right && (right & span(a,rest)))continue;
            out.must=out.dead ? result : out.must&result;
            out.dead=false;
            if(out.must==out.forced)return;  // no further weakening possible
        }
    }
    bool cut(Set a,Set b,Set c) const {
        Set x=reverse(table[a].must);
        return x && (x & (table[b].must | table[c].must | table[b|c].forced | span(b,c)));
    }
    bool check() {
        for(Set s=1;s<=all;s++)if(count(s)<=9)derive(s);
        // Order the centroid branches by strictly decreasing mask value.
        for(Set a=1;a<=all;a++) {
            if(table[a].dead || count(a)>9 || a<(1u<<18))continue;
            Set other=all^a;
            for(Set b=(other-1)&other;b;b=(b-1)&other) {
                Set c=other^b;
                if(b<c)break;
                if(count(b)>9||count(c)>9||table[b].dead||table[c].dead)continue;
                if(threePairs(a,b,c) || cut(a,b,c) || cut(b,c,a) || cut(c,a,b))continue;
                cerr<<"unexcluded centroid "<<a<<" "<<b<<" "<<c<<"\n";
                return false;
            }
        }
        return true;
    }
};
int main(){
    string word;int checked=0;
    while(cin>>word) {
        if(!Proof(word).check()) return 1;
        ++checked;
    }
    if(!checked || !cin.eof()) return 1;
    cout<<"OK positive proofs: "<<checked<<"\n";
}
