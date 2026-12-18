/* Independent referee check: exhaustive search over runs of the machine
 * "two pop stacks in parallel with a bypass" (Cioni-Ferrari-Smith, Sec. 8).
 * Operations: PUSH_j (next input entry onto stack j), POP_j (pour all of
 * stack j into the output, top first), BYPASS (next input entry to output).
 * Any interleaving is allowed.  A permutation is sortable iff some run ends
 * with output 1..n.
 *
 * Only trivially sound prunings are used:
 *  - the output only grows at its end, so a run whose output is not a prefix
 *    of 1..n is dead (so BYPASS x needs x = o+1, POP S needs S's contents
 *    read top-to-bottom to be o+1, o+2, ...);
 *  - a stack holding a larger entry above a smaller one is dead (popping it
 *    outputs a descent), so PUSH x onto S needs S empty or x < top(S).
 * With those, a stack's content is determined by its set (top = min), the
 * output is 1..o, and stack 2 = read \ [1,o] \ stack1.  State = (i,o,mask1).
 * Memoised DFS over all reachable states.
 *
 * usage: machine n [dumpfile_sortable] [dumpfile_simple]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n;
static int perm[16];
static unsigned *seen;   /* stamp per state */
static unsigned stamp;
static unsigned readmask[17]; /* values read after i entries, bit v-1 */

static int key(int i, int o, unsigned m1) { return (((i << 4) | o) << n) | m1; }

/* is set s (bitmask over values) exactly the block o+1..o+|s| ? */
static int is_block_from(unsigned s, int o) {
    if (!s) return 0;
    unsigned low = s & -s;
    int mn = __builtin_ctz(low) + 1;
    if (mn != o + 1) return 0;
    unsigned shifted = s >> (mn - 1);
    return (shifted & (shifted + 1)) == 0; /* contiguous ones */
}

static int dfs(int i, int o, unsigned m1) {
    unsigned m2 = readmask[i] & ~m1 & ~((1u << o) - 1);
    if (i == n && o == n) return 1;
    int k = key(i, o, m1);
    if (seen[k] == stamp) return 0;
    seen[k] = stamp;
    /* POP_1 */
    if (m1 && is_block_from(m1, o)) {
        int no = o + __builtin_popcount(m1);
        if (dfs(i, no, 0)) return 1;
    }
    /* POP_2 */
    if (m2 && is_block_from(m2, o)) {
        int no = o + __builtin_popcount(m2);
        if (dfs(i, no, m1)) return 1;
    }
    if (i < n) {
        int x = perm[i];
        unsigned bx = 1u << (x - 1);
        /* BYPASS */
        if (x == o + 1) { if (dfs(i + 1, o + 1, m1)) return 1; }
        /* PUSH_1 : top = min of m1 */
        if (!m1 || x < __builtin_ctz(m1) + 1) { if (dfs(i + 1, o, m1 | bx)) return 1; }
        /* PUSH_2 */
        if (!m2 || x < __builtin_ctz(m2) + 1) { if (dfs(i + 1, o, m1)) return 1; }
    }
    return 0;
}

static int is_simple(void) {
    /* no interval of length 2..n-1 */
    for (int p = 0; p < n; p++) {
        int mn = perm[p], mx = perm[p];
        for (int q = p + 1; q < n; q++) {
            if (perm[q] < mn) mn = perm[q];
            if (perm[q] > mx) mx = perm[q];
            int len = q - p + 1;
            if (len >= n) break;
            if (mx - mn == q - p) return 0;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    n = atoi(argv[1]);
    FILE *fs = argc > 2 && strcmp(argv[2], "-") ? fopen(argv[2], "w") : NULL;
    FILE *fsi = argc > 3 ? fopen(argv[3], "w") : NULL;
    size_t nst = (size_t)1 << (8 + n);
    seen = calloc(nst, sizeof(unsigned));
    for (int i = 0; i < n; i++) perm[i] = i + 1;
    unsigned long long tot = 0, sortable = 0, simples = 0, simple_sortable = 0;
    for (;;) {
        tot++;
        readmask[0] = 0;
        for (int i = 0; i < n; i++) readmask[i + 1] = readmask[i] | (1u << (perm[i] - 1));
        stamp++;
        int s = dfs(0, 0, 0);
        int si = is_simple();
        if (s) {
            sortable++;
            if (fs) { for (int i = 0; i < n; i++) fprintf(fs, "%d%c", perm[i], i == n - 1 ? '\n' : ' '); }
        }
        if (si) simples++;
        if (s && si) {
            simple_sortable++;
            if (fsi) { for (int i = 0; i < n; i++) fprintf(fsi, "%d%c", perm[i], i == n - 1 ? '\n' : ' '); }
        }
        /* next permutation */
        int i = n - 2;
        while (i >= 0 && perm[i] > perm[i + 1]) i--;
        if (i < 0) break;
        int j = n - 1;
        while (perm[j] < perm[i]) j--;
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        for (int a = i + 1, b = n - 1; a < b; a++, b--) { t = perm[a]; perm[a] = perm[b]; perm[b] = t; }
    }
    printf("n=%d perms=%llu sortable=%llu simple=%llu simple_sortable=%llu\n", n, tot, sortable, simples, simple_sortable);
    if (fs) fclose(fs);
    if (fsi) fclose(fsi);
    return 0;
}
