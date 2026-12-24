// The two chunk searches (Section "Chunks" of the paper). All comparisons are exact.
// A chunk is a letter of an unlimited alphabet. The only restrictions on a chunk sequence are
//   no five-antipower,  at most A equal chunks in a row,  at most B chunks in a row with period two.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using Byte = unsigned char;
constexpr int M = 128, NODES = 3000000;
Byte w[2 * M], v[M];
int A, B, H, n;
long long visits, hits;

void need(bool ok, const char *what) { // cannot be switched off
  if (!ok) {
    fprintf(stderr, "FAILED: %s\n", what);
    exit(1);
  }
}
// s is the start of a sequence of length m. Look only at its new prefix (front) or its new suffix.
template <bool front> bool anti(Byte *s, int m) {
  for (int b = 1; b * 5 <= m; b++) {
    Byte *t = front ? s : s + m - 5 * b;
    for (int i = 1; i < 5; i++)
      for (int j = 0; j < i; j++)
        if (!memcmp(t + i * b, t + j * b, b))
          goto next;
    return true;
  next:;
  }
  return false;
}
template <bool front> bool bad(Byte *s, int m) {
  const int length[] = {0, A + 1, B + 1};
  for (int p = 1; p <= 2; p++) {
    int d = length[p];
    if (m < d)
      continue;
    Byte *t = front ? s : s + m - d;
    if (!memcmp(t, t + p, d - p))
      return true;
  }
  return anti<front>(s, m);
}
// Constant mark, name 0. New names are given in order of first use, so one fresh name is enough at each step.
void grow(int l, int r, int fresh, bool left) {
  ++visits;
  int m = r - l;
  if (m == n) {
    ++hits;
    return;
  }
  if (!left && 2 * m >= n + H) // right flank at least as long as the left one
    grow(l, r, fresh, true);
  for (int j = 0; j <= fresh; j++) {
    if (left) {
      w[l - 1] = j;
      if (!bad<true>(w + l - 1, m + 1))
        grow(l - 1, r, fresh + (j == fresh), true);
    } else {
      w[r] = j;
      if (!bad<false>(w + l, m + 1))
        grow(l, r + 1, fresh + (j == fresh), false);
    }
  }
}
// Alternating mark, names 0 and 1 for the two alternating chunks. First list all extensions of the mark on one side,
// with every name other than 0 and 1 replaced by 2. deep = greatest total length reached below a node.
struct Node {
  int go[3], deep;
};
Node tree[NODES];
int nodes;
void gen(int m, int fresh, int node) {
  tree[node].deep = max(tree[node].deep, m);
  if (m == n)
    return;
  for (int j = 0; j <= fresh; j++) {
    v[m] = j;
    if (bad<false>(v, m + 1))
      continue;
    int &z = tree[node].go[min(2, j)];
    if (!z) {
      z = ++nodes;
      need(nodes < NODES, "node table is full");
    }
    gen(m + 1, fresh + (j == fresh), z);
    tree[node].deep = max(tree[node].deep, tree[z].deep);
  }
}
int L, R, best;
// Longest alternating stretch of names 0, 1 that starts at the nearest or second nearest unmarked chunk.
int side(int x, int end, int dir) {
  int z = 0;
  for (int i = 0; i <= 1 && x != end; i++, x += dir) {
    if (w[x] >= 2)
      continue;
    int j = x + dir;
    while (j != end && w[j] < 2 && w[j] != w[j - dir])
      j += dir;
    z = max(z, (j - x) * dir);
  }
  return z;
}
// Combine a left flank of length L and a right flank of length R.
void join(int l, int r, int u, int t) {
  ++visits;
  if (l == L && r == R) {
    ++hits;
    best = min(best, max(side(M - 1, M - l - 1, -1), side(M + H, M + H + r, 1)));
    return;
  }
  bool left = l < L && l < r;
  for (int i = 0; i < 3; i++) {
    int z = tree[left ? u : t].go[i];
    if (tree[z].deep < H + (left ? L : R)) // also when there is no such node: tree[0].deep = 0
      continue;
    if (left) {
      w[M - 1 - l] = (i < 2 && H % 2 == 0) ? 1 - i : i;
      if (l == 0 && w[M - 1] == 1) // would continue the mark
        continue;
      if (!anti<true>(w + M - 1 - l, H + r + l + 1))
        join(l + 1, r, z, t);
    } else {
      w[M + H + r] = i;
      if (r == 0 && i < 2 && i != w[M + H - 1]) // would continue the mark
        continue;
      if (!anti<false>(w + M - l, H + r + l + 1))
        join(l, r + 1, u, z);
    }
  }
}
int main() {
  for (A = 10; A <= 16; A++) {
    H = A;
    B = 2 * A + 1;
    n = A == 10 ? 60 : 6 * A - 1;
    visits = hits = 0;
    memset(w, 0, sizeof w);
    grow(M, M + H, 1, false);
    printf("constant A=%d chunks=%d visits=%lld survivors=%lld\n", A, n, visits, hits);
    fflush(stdout);
    need(hits == 0, "constant case");
  }
  for (B = 20; B <= 33; B++)
    for (H = B - B % 2; H <= B; H++) {
      n = 3 * B - 1;
      A = B / 2;
      for (int i = 0; i < H; i++)
        v[i] = w[M + i] = i % 2;
      fill(tree, tree + nodes + 1, Node{});
      nodes = 1;
      gen(H, 2, 1);
      best = 999;
      visits = hits = 0;
      for (L = 0; 2 * L <= n - H; L++) {
        R = n - H - L;
        join(0, 0, 1, 1);
      }
      printf("alternating B=%d H=%d chunks=%d nodes=%d visits=%lld survivors=%lld least stretch=%d\n", B, H, n, nodes,
             visits, hits, best);
      fflush(stdout);
      need(hits > 0 && 7 * best >= 4 * (B + 1), "alternating case");
    }
}
