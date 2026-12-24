// I(k) and A(k) for small k without any pruning: every normalised squarefree word (starting 0, 01) is visited and
// every insertion is tested by definition. Prints "k words I A".      usage: brute K
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std;
static int K, I[100], A[100]; static long words[100];
static bool squarefree(const string& w) {
    int n = w.size();
    for (int i = 0; i < n; i++) for (int p = 1; i + 2 * p <= n; p++) if (!w.compare(i, p, w, i + p, p)) return false;
    return true;
}
static void visit(string& w) {
    int k = w.size(), in = 0, all = 0;
    for (int g = 0; g <= k; g++) for (char c = '0'; c < '3'; c++) {
        if ((g > 0 && w[g - 1] == c) || (g < k && w[g] == c)) continue;      // a square of half-length 1
        string v = w; v.insert(g, 1, c);
        if (squarefree(v)) { all++; if (g > 0 && g < k) in++; }
    }
    words[k]++; I[k] = max(I[k], in); A[k] = max(A[k], all);
    if (k == K) return;
    for (char c = '0'; c < (k == 1 ? '2' : '3'); c++) { w += c; if (squarefree(w)) visit(w); w.pop_back(); }
}
int main(int argc, char** argv) {
    if (argc != 2 || (K = atoi(argv[1])) > 60 || K < 1) { printf("usage: brute K\n"); return 1; }
    string w = "0"; visit(w);
    for (int k = 1; k <= K; k++) printf("%d %ld %d %d\n", k, words[k], I[k], A[k]);
    return 0;
}
