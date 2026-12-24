// Lower bound: the four finite facts about the substitution in blocks.txt (Lemma 11 of the paper).
//   usage: lower blocks.txt        Exit code 0 only if every test passes.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
static const int L = 1080, SHORT = 1239;    // SHORT: largest half-length of a square tested in fact 4
static string H[3];
static vector<int> M[3];

static void need(bool ok, const char* what) { if (!ok) { printf("FAILED: %s\n", what); fflush(stdout); exit(1); } }

static bool squarefree(const string& w) {    // by definition
    for (size_t i = 0; i < w.size(); i++)
        for (size_t p = 1; i + 2 * p <= w.size(); p++) if (!w.compare(i, p, w, i + p, p)) return false;
    return true;
}
static vector<string> sources(int n) {
    if (!n) return {""};
    vector<string> out;
    for (const string& w : sources(n - 1)) for (char c : string("012")) if (squarefree(w + c)) out.push_back(w + c);
    return out;
}
// Insert c at gap g of the squarefree word w. Is there a square of half-length p <= SHORT with c in its first half?
// With a letters of the half before c and b = p-1-a after it, there is one exactly if
//   w[g-a:g] = w[g+p-1-a:g+p-1],   c = w[g+p-1],   w[g:g+b] = w[g+p:g+p+b].
// If this holds for some a it holds for the largest a that satisfies the first equation.
static bool in_first_half(const string& w, int g, char c) {
    int n = w.size();
    for (int p = 1; p <= SHORT && g + p <= n; p++) {
        if (w[g + p - 1] != c) continue;
        int a = 0;
        while (a < p - 1 && a < g && w[g - 1 - a] == w[g + p - 2 - a]) a++;
        int b = p - 1 - a;
        if (g + p + b <= n && !w.compare(g, b, w, g + p, b)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    need(argc == 2, "usage: lower blocks.txt");
    ifstream f(argv[1]);
    for (string& h : H) need(bool(getline(f, h)) && h.size() == L && h.find_first_not_of("012") == string::npos, "blocks");
    for (auto& m : M) {
        string line; need(bool(getline(f, line)), "marks"); stringstream s(line); int g;
        while (s >> g) { need(g >= 0 && g < L && (m.empty() || g > m.back()), "marks increase"); m.push_back(g); }
        need(m.size() == 264, "264 marks");
    }
    // fact 1: common prefixes and suffixes
    int prefix = 0, suffix = 0;
    vector<string> pairs;
    for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) if (x != y) {
        int i = 0, j = 0;
        while (i < L && H[x][i] == H[y][i]) i++;
        while (j < L && H[x][L - 1 - j] == H[y][L - 1 - j]) j++;
        prefix = max(prefix, i); suffix = max(suffix, j); pairs.push_back(H[x] + H[y]);
    }
    printf("fact 1: longest common prefix %d, longest common suffix %d\n", prefix, suffix);
    need(prefix == 324 && suffix == 555, "fact 1");
    // facts 2 and 3
    map<string, int> offset;
    for (const string& w : pairs) for (int i = 0; i < L; i++) {
        need(offset.emplace(w.substr(i, 620), i).first->second == i, "fact 2");
        for (const string& v : pairs) need(w.compare(i, 10, v, i + 1, 10) != 0, "fact 3");
    }
    printf("facts 2 and 3: 620 letters determine the offset, 10 letters never agree at neighbouring offsets\n");
    // fact 4
    for (int k = 1; k <= 4; k++) {
        int edits = 0; auto src = sources(k);
        for (const string& s : src) {
            string w; for (char c : s) w += H[c - '0'];
            int n = w.size();
            for (int p = 1; p <= SHORT && 2 * p <= n; p++) {
                int run = 0;                            // consecutive positions i with w[i] = w[i+p]
                for (int i = 0; i + p < n; i++) { run = w[i] == w[i + p] ? run + 1 : 0; need(run < p, "fact 4, unchanged image"); }
            }
            string r(w.rbegin(), w.rend());
            for (int j = 0; j < k; j++) for (int m : M[s[j] - '0']) {
                int g = j * L + m;
                if (!g) continue;
                char c = '0' + '1' + '2' - w[g - 1] - w[g];
                need(!in_first_half(w, g, c) && !in_first_half(r, n - g, c), "fact 4, marked insertion"); edits++;
            }
        }
        printf("fact 4: source length %d, %zu sources, %d single insertions, no square\n", k, src.size(), edits);
        need(edits == (int)src.size() * (264 * k - 1), "number of insertions");
    }
    return 0;
}
