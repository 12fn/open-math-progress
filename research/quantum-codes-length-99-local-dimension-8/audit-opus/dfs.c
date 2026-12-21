// Exhaustive pure-distance check: for every set of s sites, the 6s pairing columns
// (restricted to the first m check rows) must be linearly independent over GF(2).
// usage: dfs cols.txt m s sym worker nworkers
// sym=1: only subsets whose smallest non-fixed site sits at orbit position 0 (Frobenius reps).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 col[99][6];
static int m, s, sym, worker, nw;
static u64 bvec[64]; static int blead[64]; static int nb = 0;
static unsigned long long leaves = 0, failures = 0, nodes2 = 0;
static int chosen[16];

static int add_site(int t) { // returns 1 if all 6 columns independent (pushed), else 0 (state restored)
  int start = nb;
  for (int c = 0; c < 6; c++) {
    u64 v = col[t][c];
    for (int k = 0; k < nb; k++) v ^= bvec[k] & (0 - ((v >> blead[k]) & 1));
    if (!v) { nb = start; return 0; }
    bvec[nb] = v; blead[nb] = 63 - __builtin_clzll(v); nb++;
  }
  return 1;
}
static int canon_ok(int depth, int t) {
  if (!sym) return 1;
  // first chosen element >= 1 must be at orbit position 0
  int anyNonzero = 0;
  for (int i = 0; i < depth; i++) if (chosen[i] >= 1) anyNonzero = 1;
  if (anyNonzero) return 1;
  if (t == 0) return 1;
  return ((t - 1) % 7) == 0;
}
static void dfs(int depth, int start) {
  if (depth == 2) { nodes2++; if ((nodes2 % nw) != (unsigned)worker) return; }
  for (int t = start; t < 99; t++) {
    if (!canon_ok(depth, t)) continue;
    int saved = nb;
    if (depth + 1 == s) {
      leaves++;
      if (!add_site(t)) {
        failures++;
        if (failures <= 5) { fprintf(stderr, "dependent set:"); for (int i = 0; i < depth; i++) fprintf(stderr, " %d", chosen[i]); fprintf(stderr, " %d\n", t); }
      }
      nb = saved;
    } else {
      if (!add_site(t)) {
        // a dependent subset at smaller size: count it (would also be a failure for supersets)
        failures++;
        if (failures <= 5) { fprintf(stderr, "dependent prefix at depth %d\n", depth + 1); }
        nb = saved; continue;
      }
      chosen[depth] = t;
      dfs(depth + 1, t + 1);
      nb = saved;
    }
  }
}
int main(int argc, char **argv) {
  if (argc != 7) { fprintf(stderr, "usage\n"); return 2; }
  FILE *f = fopen(argv[1], "r"); m = atoi(argv[2]); s = atoi(argv[3]); sym = atoi(argv[4]); worker = atoi(argv[5]); nw = atoi(argv[6]);
  u64 mask = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
  for (int t = 0; t < 99; t++) for (int c = 0; c < 6; c++) { unsigned long long v; if (fscanf(f, "%llu", &v) != 1) return 3; col[t][c] = v & mask; }
  fclose(f);
  if (s < 3) { fprintf(stderr, "s>=3 needed for work split\n"); return 2; }
  dfs(0, 0);
  printf("m=%d s=%d sym=%d worker=%d/%d leaves=%llu failures=%llu\n", m, s, sym, worker, nw, leaves, failures);
  return failures ? 1 : 0;
}
