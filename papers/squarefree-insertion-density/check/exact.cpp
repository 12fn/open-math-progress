// Exact values of I(k) and, for small k, of A(k), by branch and bound. Prints one line "k I A word" for each k:
// the word has length k and attains I(k). A = -1 means not computed.
//   usage: exact KI KA        (values of I up to KI <= 900, of A up to KA)
//
// Put F(n) = I(n+1), the maximum for n internal gaps. The pruning uses only F(m+n) <= F(m)+F(n) and the exact values
// already found. It does not use the density theorem. Letters are placed from left to right, starting with 01.
// The set of gaps that are still legal in the prefix is kept, so it can only shrink.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
static const int MAX = 1000;
static int F[MAX], gaps, target;
static bool ends;
static char w[MAX];
static string best;

static void need(bool ok, const char* what) { if (!ok) { printf("FAILED: %s\n", what); fflush(stdout); exit(1); } }
static bool square_suffix(const char* a, int n) {
    for (int p = 1; 2 * p <= n; p++) if (!memcmp(a + n - p, a + n - 2 * p, p)) return true;
    return false;
}
static bool square_prefix(const char* a, int n) {
    for (int p = 1; 2 * p <= n; p++) if (!memcmp(a, a + p, p)) return true;
    return false;
}
// first n letters of w with letter c inserted at gap g: does the result end with a square?
static bool inserted(int n, int g, char c) {
    static char v[MAX + 1];
    memcpy(v, w, g); v[g] = c; memcpy(v + g + 1, w + g, n - g);
    return square_suffix(v, n + 1);
}
// legal: the gaps that are legal in the first n letters. Returns true if target can be reached.
static bool search(int n, const vector<int>& legal) {
    int have[MAX] = {0};                                   // have[t]: legal gaps among 1..t
    for (int g : legal) have[g] = 1;
    for (int g = 1; g < n; g++) have[g] += have[g - 1];
    int internal = target - (ends ? 4 : 0);
    for (int t = 1; t < n; t++) for (int s = 0; s < t; s++)
        if (F[s] + have[t] - have[s] + F[gaps - t] < internal) return false;
    if (n == gaps + 1) {
        int c = have[gaps];
        if (ends) for (char x = 0; x < 3; x++) {
            w[n] = x; if (!square_suffix(w, n + 1)) c++;
            char v[MAX + 1]; v[0] = x; memcpy(v + 1, w, n); if (!square_prefix(v, n + 1)) c++;
        }
        if (c < target) return false;
        best.clear(); for (int i = 0; i < n; i++) best += char('0' + w[i]);
        return true;
    }
    for (char x = 0; x < 3; x++) {
        w[n] = x;
        if (square_suffix(w, n + 1)) continue;
        vector<int> next;
        for (int g : legal) if (!inserted(n + 1, g, 3 - w[g - 1] - w[g])) next.push_back(g);
        char t = 3 - w[n - 1] - x;
        if (!inserted(n, n, t) && !inserted(n + 1, n, t)) next.push_back(n);
        if (search(n + 1, next)) return true;
    }
    return false;
}
int main(int argc, char** argv) {
    need(argc == 3 && atoi(argv[1]) <= 900, "usage: exact KI KA");
    int KI = atoi(argv[1]), KA = atoi(argv[2]);
    for (int k = 2; k <= KI; k++) {
        gaps = k - 1; w[0] = 0; w[1] = 1;
        ends = false; target = F[gaps - 1] + 1;            // I(k) <= I(k-1) + 1
        F[gaps] = 0;
        while (!search(2, {1})) { target--; need(target >= 0, "a word exists"); }
        F[gaps] = target; string word = best; int A = -1;
        if (k <= KA) { ends = true; target = F[gaps] + 4; while (!search(2, {1})) target--; A = target; }
        printf("%d %d %d %s\n", k, F[gaps], A, word.c_str()); fflush(stdout);
    }
    return 0;
}
