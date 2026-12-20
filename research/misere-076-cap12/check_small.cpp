// Standalone replay from the digits of 0.76, without heap reductions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr int K = 12, W = 84;
using Board = array<int, K+1>;  // entry 0 unused
int ways[K+1][W+1];
vector<unsigned char> losing;
vector<Board> bounded;

void require(bool ok, const string &what) {
    if (!ok) throw runtime_error(what);
}

// Zero-based rank in increasing lexicographic order of (x12,...,x1).
// For fixed larger coordinates, count the completions with coordinate
// k strictly smaller by excluding those with at least x[k] copies.
int index_of(const Board &x) {
    int room = W, rank = 0;
    for (int k = K; k >= 1; --k) {
        int after = room - k*x[k];
        rank += ways[k][room] - ways[k][after];
        room = after;
    }
    return rank;
}

Board sum(const Board &x, const Board &y) {
    Board z{};
    for (int k = 1; k <= K; ++k) z[k] = x[k]+y[k];
    return z;
}

// All successors precede x since only smaller heaps are created.
// Evaluate the successor, with no convention for a zero heap needed.
bool is_p(Board x) {
    bool played = false;
    for (int k = 1; k <= K; ++k) {
        if (!x[k]) continue;
        --x[k];
        for (int take = 1; take <= 2 && take <= k; ++take) {
            int digit = take == 1 ? 7 : 6;
            int rem = k-take;
            for (int a = 0; a <= rem-a; ++a) {
                int b = rem-a;
                int heaps = (a != 0) + (b != 0);
                if (!(digit & (1 << heaps))) continue;
                played = true;
                if (a) ++x[a];
                if (b) ++x[b];
                bool wins = losing.at(index_of(x));
                if (wins) return false;
                if (a) --x[a];
                if (b) --x[b];
            }
        }
        ++x[k];
    }
    return played; // terminal is N
}

void generate(Board &x, int k, int room, int heaps) {
    if (k == 0) {
        require(index_of(x) == int(losing.size()), "rank");
        losing.push_back(is_p(x));
        if (heaps <= 5 && W-room <= 38) bounded.push_back(x);
        return;
    }
    for (int n = 0; k*n <= room; ++n) {
        x[k] = n;
        generate(x, k-1, room-k*n, heaps+n);
    }
}

int read_num(istream &in, int lo, int hi) {
    int n;
    require(bool(in >> n) && lo <= n && n <= hi, "invalid integer");
    return n;
}

Board read_pos(istream &in, int bound = 38) {
    int n = read_num(in,0,5), weight = 0;
    Board x{};
    while (n--) {
        int k = read_num(in,1,K);
        ++x[k];
        weight += k;
    }
    require(weight <= bound, "position too heavy");
    return x;
}

int main(int argc, char **argv) try {
    require(argc == 2, "usage: ./check_small certificates/small.txt");
    ifstream cert(argv[1]);
    int rows = read_num(cert,56,56), cols = read_num(cert,19,19);
    vector<Board> tests, reps;
    vector<string> bits(rows);
    for (int t = 0; t < cols; ++t) tests.push_back(read_pos(cert));
    for (int r = 0; r < rows; ++r) {
        reps.push_back(read_pos(cert));
        require(bool(cert >> bits[r]) && int(bits[r].size()) == cols, "bad row");
    }
    Board first = read_pos(cert,35), second = read_pos(cert,35), test = read_pos(cert,49);
    string extra, answers;
    require(bool(cert >> answers) && answers.size() == 2, "bad extra column");
    require(!(cert >> extra), "trailing data");

    // ways[k][w] counts all partitions of weight <= w into parts <= k.
    for (int w = 0; w <= W; ++w) ways[0][w] = 1;
    for (int k = 1; k <= K; ++k)
        for (int w = 0; w <= W; ++w)
            ways[k][w] = ways[k-1][w] + (w >= k ? ways[k][w-k] : 0);
    losing.reserve(ways[K][W]);
    Board x{};
    generate(x,K,W,0);
    require(int(losing.size()) == ways[K][W] && bounded.size() == 5004, "enumeration");
    for (int r = 0; r < rows; ++r)
        for (int t = 0; t < cols; ++t) {
            char ans = losing.at(index_of(sum(reps[r],tests[t]))) ? 'P' : 'N';
            require(ans == bits[r][t], "wrong P/N entry");
        }
    require(set<string>(bits.begin(),bits.end()).size() == 56, "repeated signature");
    // Also check the exact row count against the entire bounded test set.
    set<vector<uint64_t>> profiles;
    for (const Board &r : bounded) {
        vector<uint64_t> profile((bounded.size()+63)/64);
        for (size_t t = 0; t < bounded.size(); ++t)
            if (losing.at(index_of(sum(r,bounded[t]))))
                profile[t/64] |= uint64_t(1) << (t%64);
        profiles.insert(profile);
    }
    require(profiles.size() == 56, "wrong bounded row count");
    require(find(reps.begin(),reps.end(),first) != reps.end(), "missing first board");
    for (const Board &t : bounded)
        require(losing.at(index_of(sum(first,t))) == losing.at(index_of(sum(second,t))),
                "pair already separated");
    string actual;
    for (const Board &r : {first,second})
        actual += losing.at(index_of(sum(r,test))) ? 'P' : 'N';
    require(actual == answers && actual[0] != actual[1], "wrong extra separation");
    cout << "PASS: " << losing.size() << " positions, " << bounded.size()
         << " x " << bounded.size() << " has 56 rows up to equality; 56 x 19 witness OK; "
         << "extra test splits a pair (" << actual << ")\n";
    return 0;
} catch (const exception &e) {
    cerr << "REJECT: " << e.what() << "\n";
    return 1;
}
