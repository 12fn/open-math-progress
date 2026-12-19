// Heuristic witness search, independent of both replays. A failed run proves nothing.
// Build with g++ -O3 -std=c++17 find.cpp -o find-piles
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;
using Hash = uint64_t;
constexpr int width = 28;  // Includes sentinels
int n, target;
array<int, 442> path;
Hash salt[width][width];

// In a row are the two destinations currently at one position.
// The transpose keeps the two positions currently holding one label.
struct Rows {
    int8_t low[width]{}, high[width]{};

    bool done(int i) const { return low[i] == i && high[i] == i; }

    // Restrict to standard moves, avoiding closure at a wrong position.
    bool usable(int i) const {
        return !done(i) && !done(i+1)
            && (low[i] > low[i+1] || (low[i] == low[i+1] && low[i] == i))
            && (high[i] > high[i+1] || (high[i] == high[i+1] && high[i] == i+1));
    }

    void update(unsigned& mask, int i) const {
        if (i <= 0 || i >= n) return;
        if (usable(i)) mask |= 1u << i;
        else mask &= ~(1u << i);
    }

    void relocate(int label, int old, int dest) {
        if (low[label] == high[label])
            (old < dest ? high[label] : low[label]) = dest;
        else if (low[label] == old) low[label] = dest;
        else high[label] = dest;
    }
};

struct State {
    Rows row, trans;
    unsigned moves = 0, reverseMoves = 0;
    int left = target;
    int spare = target - n*n/2; // left minus half the sum of distances
    Hash key = 91232;

    State() {
        for (int i = 1; i <= n; i++)
            row.low[i] = row.high[i] = n+1-i;
        trans = row;
        for (int i = 1; i < n; i++) row.update(moves,i);
        reverseMoves = moves;
    }

    // Called only on a set bit in moves. Discard the copy on failure.
    bool play(int i) {
        int x = row.high[i], y = row.low[i+1];
        spare -= (x <= i) + (y > i);
        if (spare < 0) return false;
        --left;
        key ^= salt[i][x] ^ salt[i+1][x] ^ salt[i][y] ^ salt[i+1][y];
        trans.relocate(x,i,i+1);
        trans.relocate(y,i+1,i);
        row.high[i] = row.low[i];
        row.low[i] = y;
        row.low[i+1] = row.high[i+1];
        row.high[i+1] = x;
        for (int t : {i-1,i,i+1}) row.update(moves,t);
        for (int t : {x-1,x,y-1,y}) trans.update(reverseMoves,t);
        if (row.done(i) || row.done(i+1))
            for (int j = 1; j <= i; j++) if (row.high[j] > i) return false;
        return true;
    }
};

// Drive the nearest available copy of the chosen endpoint label to that end.
bool sweep(State& s, char direction) {
    int a = 1, b = n;
    while (a <= n && s.row.done(a)) ++a;
    while (b > 0 && s.row.done(b)) --b;
    if (a >= b) return false;
    bool right = direction == 'R';
    int d = right ? 1 : -1, end = right ? b : a, j = end - d;
    while (j >= a && j <= b && (right ? s.row.high[j] : s.row.low[j]) != end)
        j -= d;
    if (j < a || j > b || abs(j-end) < 2 || abs(j-end) > s.left) return false;
    while (j != end) {
        int i = right ? j++ : --j;
        path[target - s.left] = i;
        if (!(s.moves >> i & 1) || !s.play(i)) return false;
    }
    return true;
}

struct Prefix { State state; vector<int> moves; };
vector<Prefix> prefixes;
unordered_set<Hash> generated;
void save(const State& s) {
    prefixes.push_back({s, vector<int>(path.begin(),path.begin()+target-s.left)});
}
void generate(const State& s) {
    if (generated.size() > 300000 || !generated.insert(s.key).second) return;
    bool extended = false;
    if (s.left > 72) {
        for (char d : {'L','R'}) {
            if (s.left == target && d == 'R') continue; // mirror
            State t = s;
            if (sweep(t,d)) {
                extended = true;
                generate(t);
            }
        }
    }
    if (!extended || s.left < 97) save(s);
}

// Bounded DFS. The transposed move set is a heuristic filter.
// A fixed-size cache of fingerprints can miss paths through collisions.
Hash cache[1<<25];
Hash& slot(Hash h) { return cache[h >> 39]; }
int budget;
struct Wave { int start, dir, len; };
bool solve(const State& s) {
    if (!s.left) {
        for (int i = 1; i <= n; i++) if (!s.row.done(i)) return false;
        return true;
    }
    if (!s.moves || !s.reverseMoves || slot(s.key) == s.key || --budget < 0) return false;
    vector<Wave> waves;
    for (int i = 1; i < n; i++) {
        if (!(s.moves >> i & 1)) continue;
        for (int d : {1,-1}) {
            State t = s;
            for (int j=i, len=1; t.left && (t.moves >> j & 1); j+=d, len++) {
                if (!t.play(j)) break;
                if (t.left && (!t.moves || !t.reverseMoves)) break;
                if (slot(t.key) == t.key || (len == 1 && d == 1)) continue;
                waves.push_back({i,d,len});
            }
        }
    }
    for (auto it=waves.begin(); it!=waves.end(); ++it) {
        auto longest = max_element(it, waves.end(), [](Wave a, Wave b){return a.len < b.len;});
        iter_swap(it,longest);
        State t = s;
        for (int j=0; j<it->len; j++) {
            int i = it->start+j*it->dir;
            path[target-t.left] = i;
            t.play(i);
        }
        if (solve(t)) return true;
        if (budget < 0) return false;
    }
    slot(s.key) = s.key;
    return false;
}

int main(int argc, char **argv) {
    if ((argc != 2 && argc != 3) || (string(argv[1]) != "24" && string(argv[1]) != "26")) {
        cerr << "usage: find-piles {24|26} [LR-prefix]\n";
        return 2;
    }
    n = stoi(argv[1]);
    target = n*(2*n-1)/3;
    mt19937 gen(784);
    for (int i=0; i<32; i++) for (int j=0; j<32; j++) {
        Hash h = Hash(gen()) << 32;
        h |= gen();
        if (i<width && j<width) salt[i][j] = h;
    }
    State initial;
    if (argc == 3) {
        for (char d : string(argv[2]))
            if ((d!='L' && d!='R') || !sweep(initial,d)) return 2;
        save(initial);
    } else {
        generate(initial);
        sort(prefixes.begin(),prefixes.end(),[](const Prefix& a,const Prefix& b) {
            return a.state.left < b.state.left;
        });
    }
    for (const auto& prefix : prefixes) {
        copy(prefix.moves.begin(),prefix.moves.end(),path.begin());
        budget = 15000;
        if (solve(prefix.state)) {
            cout << n << '\n';
            for (int j=0; j<target; j++) cout << path[j] << (j+1==target ? '\n' : ' ');
            return 0;
        }
    }
    cerr << "No witness in this run.\n";
    return 1;
}
