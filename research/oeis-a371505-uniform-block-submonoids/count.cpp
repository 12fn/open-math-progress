// Count antichains. Input is one order k. Output is a text certificate.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Word = uint64_t;
struct Mask {
    array<Word,4> a{};
    void add(int x) { a.at(x/64) |= Word(1) << (x%64); }
    bool operator==(const Mask&) const = default;
    int size() const {
        int k = 0;
        for (Word w : a) k += popcount(w);
        return k;
    }
    Mask operator&(Mask y) const {
        for (int i=0; i<4; i++) y.a[i] &= a[i];
        return y;
    }
    Mask operator|(Mask y) const {
        for (int i=0; i<4; i++) y.a[i] |= a[i];
        return y;
    }
    Mask operator-(Mask y) const {
        for (int i=0; i<4; i++) y.a[i] = a[i] & ~y.a[i];
        return y;
    }
    int pop() {
        for (int i=0; i<4; i++) if (a[i]) {
            int j = countr_zero(a[i]);
            a[i] &= a[i]-1;
            return i*64+j;
        }
        return -1;
    }
};
struct Hash {
    size_t operator()(const Mask& m) const {
        Word h = 0;
        for (Word w : m.a) {
            h = (h+w)*11995408973635179863ULL;
            h ^= h>>33;
        }
        return h;
    }
};
Word plus_checked(Word a, Word b) {
    if (numeric_limits<Word>::max()-a < b) throw overflow_error("sum");
    return a+b;
}
Word times_checked(Word a, Word b) {
    if (b && numeric_limits<Word>::max()/b < a) throw overflow_error("product");
    return a*b;
}

using Parts = vector<int>;
map<Parts,int> id;
vector<Parts> vertex;
Mask below[256], closed[256], full;

void generate(Parts& p, int left, int bound) {
    if (!left) {
        if (p.front()>1) {
            id[p] = vertex.size();
            vertex.push_back(p);
        }
        return;
    }
    for (int i=min(left,bound); i>0; --i) {
        p.push_back(i);
        generate(p,left-i,i);
        p.pop_back();
    }
}
void build(int k) {
    Parts p;
    generate(p,k,k);
    if (vertex.size()>256) throw length_error("mask");
    for (int i=0; i<int(vertex.size()); ++i) {
        full.add(i);
        below[i].add(i);
        p = vertex[i];
        auto link = [i](Parts q) {
            sort(q.rbegin(),q.rend());
            int j = id.at(q);
            if (j>=i) throw logic_error("merge order");
            below[i] = below[i] | below[j];
        };
        // Merge two parts, of which at least one is nonsingleton.
        int r = 0;
        for (; r<int(p.size()) && p[r]>1; ++r) {
            for (int j=r+1; j<int(p.size()); ++j) {
                Parts q = p;
                q[r] += q[j];
                q.erase(q.begin()+j);
                link(q);
            }
        }
        // Or combine s ones where s is the least nonsingleton.
        int s = p[r-1];
        if (int(p.size())-r>=s) {
            Parts q = p;
            q.resize(p.size()-s);
            q.push_back(s);
            link(q);
        }
        closed[i] = below[i];
        Mask t = below[i];
        for (int j; (j=t.pop())>=0;) closed[j].add(i);
    }
}

unordered_map<Mask,Word,Hash> memo;
Word count_sets(Mask a) {
    Mask scan=a, active;
    int best=1, x=-1;
    for (int j; (j=scan.pop())>=0;) {
        int s = (a & closed[j]).size();
        if (s>1) active.add(j);
        if (s>best) best=s, x=j;
    }
    int isolated = a.size()-active.size();
    if (isolated>=64) throw overflow_error("isolates");
    Word factor = Word(1)<<isolated;
    if (x<0) return factor;
    auto it = memo.find(active);
    if (it!=memo.end()) return times_checked(factor,it->second);

    Mask one;
    one.add(x);
    Mask frontier=one, component=one;
    for (int j; (j=frontier.pop())>=0;) {
        Mask fresh = (closed[j] & active) - component;
        component = component | fresh;
        frontier = frontier | fresh;
    }
    Word result;
    if (component==active) {
        result = plus_checked(count_sets(active-one),count_sets(active-closed[x]));
    } else {
        result = times_checked(count_sets(component),count_sets(active-component));
    }
    memo.emplace(active,result);
    return times_checked(factor,result);
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    int k = stoi(argv[1]);
    if (k<1 || k>16) return 2;
    build(k);
    cout << "order " << k << ' ' << vertex.size() << '\n';
    for (int i=0; i<int(vertex.size()); ++i) {
        cout << "down " << i;
        Mask t = below[i];
        for (int j; (j=t.pop())>=0;) cout << ' ' << j;
        cout << '\n';
    }
    // Classify nonempty antichains by their first member in a greedy order.
    Word total = 1; // empty antichain
    Mask left = full;
    while (left.size()) {
        Mask t = left;
        int best=0, x=-1;
        for (int i; (i=t.pop())>=0;) {
            int s = (left & closed[i]).size();
            if (s>best) best=s, x=i;
        }
        Word term = count_sets(left-closed[x]);
        cout << "first " << x << ' ' << term << '\n';
        total = plus_checked(total,term);
        Mask one;
        one.add(x);
        left = left-one;
    }
    if (total!=count_sets(full)) throw logic_error("total");
    cout << "total " << total << '\n';
}
