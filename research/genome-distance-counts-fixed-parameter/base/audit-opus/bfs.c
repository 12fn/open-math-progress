// Independent brute force: all perfect matchings on 2n extremities, BFS k-break distance
// from the reference circle, aggregated by (h = #chromosomes, cycle type of B u G, d).
// Usage: bfs n k   -> lines: h <TAB> type(comma, desc) <TAB> d <TAB> count
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n, k, V;
static int64_t rank_of(const int *p) {
  int used[32] = {0}; int64_t r = 0;
  for (int v = 0; v < V; v++) {
    if (used[v]) continue;
    int w = p[v], j = 0, rem = 0;
    for (int x = v + 1; x < V; x++) if (!used[x]) { if (x == w) j = rem; rem++; }
    r = r * rem + j; used[v] = used[w] = 1;
  }
  return r;
}
static void unrank(int64_t r, int *p) {
  int digits[16], rad[16], m = V / 2;
  for (int i = m - 1; i >= 0; i--) { int R = 2 * (m - i) - 1; rad[i] = R; digits[i] = r % R; r /= R; }
  int used[32] = {0};
  for (int i = 0; i < m; i++) {
    int v = 0; while (used[v]) v++;
    int j = digits[i], c = 0, w = -1;
    for (int x = v + 1; x < V; x++) if (!used[x]) { if (c == j) { w = x; break; } c++; }
    p[v] = w; p[w] = v; used[v] = used[w] = 1;
  }
}
// all perfect matchings of a vertex list
static int nm; static int mt[200000][16];
static void genm(int *vs, int cnt, int *cur, int depth) {
  if (cnt == 0) { memcpy(mt[nm++], cur, sizeof(int) * 16); return; }
  int a = vs[0];
  for (int i = 1; i < cnt; i++) {
    int b = vs[i]; int rest[16], rc = 0;
    for (int t = 1; t < cnt; t++) if (t != i) rest[rc++] = vs[t];
    cur[2 * depth] = a; cur[2 * depth + 1] = b;
    genm(rest, rc, cur, depth + 1);
  }
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); k = atoi(argv[2]); V = 2 * n; if (k > n) k = n;
  int64_t N = 1; for (int i = 1; i < 2 * n; i += 2) N *= i;
  signed char *dist = malloc(N); memset(dist, -1, N);
  int64_t *queue = malloc(sizeof(int64_t) * N);
  int B[32]; for (int i = 0; i < n; i++) { int a = 2 * i + 1, b = 2 * ((i + 1) % n); B[a] = b; B[b] = a; }
  if (n == 1) { B[0] = 1; B[1] = 0; }
  // matchings on 2k positions 0..2k-1
  int pos[16]; for (int i = 0; i < 2 * k; i++) pos[i] = i; int cur[16]; nm = 0; genm(pos, 2 * k, cur, 0);
  int64_t s = rank_of(B); dist[s] = 0; int64_t qh = 0, qt = 0; queue[qt++] = s;
  int p[32], q2[32];
  while (qh < qt) {
    int64_t r = queue[qh++]; unrank(r, p); int d = dist[r];
    // edges list
    int ea[16], eb[16], ne = 0; for (int v = 0; v < V; v++) if (p[v] > v) { ea[ne] = v; eb[ne] = p[v]; ne++; }
    // subsets of size k
    for (int mask = 0; mask < (1 << ne); mask++) {
      if (__builtin_popcount(mask) != k) continue;
      int vs[16], c = 0; for (int e = 0; e < ne; e++) if (mask >> e & 1) { vs[c++] = ea[e]; vs[c++] = eb[e]; }
      for (int t = 0; t < nm; t++) {
        memcpy(q2, p, sizeof(int) * V);
        for (int z = 0; z < k; z++) { int a = vs[mt[t][2 * z]], b = vs[mt[t][2 * z + 1]]; q2[a] = b; q2[b] = a; }
        int64_t r2 = rank_of(q2);
        if (dist[r2] < 0) { dist[r2] = d + 1; queue[qt++] = r2; }
      }
    }
  }
  if (qt != N) { fprintf(stderr, "unreached %lld\n", (long long)(N - qt)); return 1; }
  // aggregate: for each matching compute h and cycle type
  for (int64_t r = 0; r < N; r++) {
    unrank(r, p);
    int seen[32] = {0}, h = 0;
    for (int v = 0; v < V; v++) if (!seen[v]) { h++; int x = v; do { seen[x] = 1; int y = x ^ 1; seen[y] = 1; x = p[y]; } while (x != v); }
    int sn[32] = {0}, ty[16], nt = 0;
    for (int v = 0; v < V; v++) if (!sn[v]) { int len = 0, x = v; do { sn[x] = 1; int y = B[x]; sn[y] = 1; len++; x = p[y]; } while (x != v); ty[nt++] = len; }
    for (int i = 0; i < nt; i++) for (int j = i + 1; j < nt; j++) if (ty[j] > ty[i]) { int t = ty[i]; ty[i] = ty[j]; ty[j] = t; }
    printf("%d\t", h); for (int i = 0; i < nt; i++) printf(i ? ",%d" : "%d", ty[i]); printf("\t%d\n", dist[r]);
  }
  return 0;
}
