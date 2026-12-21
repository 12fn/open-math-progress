#include "gtools.h"
/* Reject if the newest vertex (n-1) lies on a cycle of length < GIRTH.
   Valid hereditary prune: earlier levels already have girth >= GIRTH. */
#ifndef GIRTH
#define GIRTH 8
#endif
int girthprune(graph *g, int n, int maxn)
{
    int v = n-1, i, d, x, y;
    setword nb = g[v], all = ALLMASK(n) & ~bit[v];
    setword rest;
    /* for each neighbour u, BFS in G-v up to depth GIRTH-3 */
    rest = nb;
    while (rest) {
        int u = FIRSTBITNZ(rest); rest ^= bit[u];
        setword seen = bit[u], frontier = bit[u];
        setword others = nb & ~bit[u];
        for (d = 1; d <= GIRTH-3; ++d) {
            setword nf = 0, f = frontier;
            while (f) { x = FIRSTBITNZ(f); f ^= bit[x]; nf |= g[x]; }
            nf &= all & ~seen;
            if (nf & others) return 1;
            seen |= nf; frontier = nf;
            if (!nf) break;
        }
    }
    return 0;
}
