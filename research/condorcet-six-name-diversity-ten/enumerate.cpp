// Exhaust every normalized ten-name rule assignment with local minimum >=39.
// The six-name search follows base/search.cpp. Its scored output is compared
// to the base certificate. The extension uses one prefix state per six-set.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;
constexpr int cutoff = 39;
using Mask = bitset<720>;
using Triple = array<int,3>;
vector<Triple> triples;
Mask allowed[20][6];
vector<pair<string,int>> relation;

void require(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}

void prepare() {
    // The list for any initial segment of names is a prefix.
    for (int c=2; c<10; ++c)
        for (int b=1; b<c; ++b)
            for (int a=0; a<b; ++a)
                triples.push_back({a,b,c});
    require(triples.size()==120, "wrong triple count");

    // p maps each of the six names to a position, 0 = best.
    array<int,6> p{0,1,2,3,4,5};
    int index = 0;
    do {
        for (int i=0; i<20; ++i) {
            auto t = triples[i];
            int digit = 0;
            for (int role=0; role<3; ++role) {
                int pos = 0;
                for (int x : t) pos += (p[x] < p[t[role]]);
                for (int ban=0; ban<3; ++ban) if (ban!=role)
                    allowed[i][digit++].set(index, pos!=ban);
            }
        }
        ++index;
    } while (next_permutation(p.begin(),p.end()));
    require(index==720, "wrong permutation count");
}

// Bit i of pending means the rule on triple i has yet to be specified.
// The cost only orders the branches. A zero means no child can reach 39.
void build(unsigned pending, const Mask& live, string& w) {
    if (!pending) {
        relation.emplace_back(w,int(live.count()));
        return;
    }
    int next = -1, best = 6*720+1;
    for (int i=0; i<20; ++i) if (pending & (1u<<i)) {
        int cost = 0;
        for (auto& m : allowed[i])
            cost += max(0, int((live&m).count())-cutoff+1);
        if (!cost) return;
        if (cost<best) { best=cost; next=i; }
    }
    for (int d=0; d<6; ++d) {
        Mask child = live & allowed[next][d];
        if (child.count()<cutoff) continue;
        w[next] = char('0'+d);
        build(pending^(1u<<next),child,w);
    }
}

struct Node {
    int go[6]{};
    unsigned choices = 0; // bit d iff go[d] is present
    int score = 0;
};
vector<Node> trie(2); // 0 = missing, 1 = root

void compile_table(const string& file) {
    ifstream cert(file);
    require(cert.good(),"missing six-point certificate");
    sort(relation.begin(),relation.end());
    string line;
    for (const auto& [word,score] : relation) {
        require(getline(cert,line) && line==word+" "+to_string(score),
                "six-point certificate mismatch");
        int v=1;
        for (char c : word) {
            int d=c-'0';
            if (!trie[v].go[d]) {
                trie[v].choices |= 1u<<d;
                trie[v].go[d] = int(trie.size());
                trie.emplace_back();
            }
            v=trie[v].go[d];
        }
        require(!trie[v].score,"duplicate local assignment");
        trie[v].score=score;
    }
    require(cert.peek()==EOF && !cert.bad(),"extra data or read error");
    cerr << "Verified " << relation.size() << " scored six-name assignments\n";
}

vector<int> affected[120];
array<int,210> state;
string word(120,'?');
size_t emitted=0;

void init_sets() {
    int k=0;
    for (int mask=0; mask<(1<<10); ++mask) if (bitset<10>(mask).count()==6) {
        int length=0;
        for (int i=0; i<120; ++i) {
            auto [a,b,c]=triples[i];
            int t=(1<<a)|(1<<b)|(1<<c);
            if ((t & mask)==t) {
                affected[i].push_back(k);
                ++length;
            }
        }
        require(length==20,"six-set incidence count");
        ++k;
    }
    require(k==210,"wrong number of six-sets");
    for (auto& row : affected) require(row.size()==35,"triple incidence count");
    state.fill(1);
}

void visit(int depth) {
    if (depth==120) {
        int score=720;
        for (int v : state) score=min(score,trie[v].score);
        require(score>=cutoff,"incomplete local word");
        require(score<40,"local system with minimum at least 40 found");
        ++emitted;
        cout << word << '\n';
        return;
    }
    const auto& sets=affected[depth];
    int saved[35];
    unsigned choices=63;
    for (int j=0; j<35; ++j) {
        saved[j]=state[sets[j]];
        choices &= trie[saved[j]].choices;
        if (!choices) return; // no state changed yet
    }
    for (int d=0; d<6; ++d) if (choices & (1u<<d)) {
        word[depth]=char('0'+d);
        for (int j=0; j<35; ++j) state[sets[j]]=trie[saved[j]].go[d];
        visit(depth+1);
    }
    for (int j=0; j<35; ++j) state[sets[j]]=saved[j];
}
}

int main(int argc, char** argv) try {
    require(argc==2,"usage: enumerate SIX_FILE > SYSTEMS_FILE");
    prepare();
    string pattern(20,'?');
    build((1u<<20)-1,Mask().set(),pattern);
    compile_table(argv[1]);
    init_sets();
    visit(0);
    cout.flush();
    require(cout.good(),"write failed");
    cerr << "Ten names, minimum local score 39 = " << emitted
         << ", minimum >= 40 = 0\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "REJECT " << e.what() << '\n';
    return 1;
}
