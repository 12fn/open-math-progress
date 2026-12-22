/* Counts the orders of M stations that, repeated forever, give the least
   throughput. Written separately from the referee's program. It follows the
   departure times themselves: row[j] is the time the latest customer left
   station j. The first station is fixed, so each printed count is M times
   the number found (rotations have the same throughput).

   cc -O2 -fopenmp count_minimizers.c -o count && ./count 11            */
#include <stdio.h>
#include <stdlib.h>

/* Exact time per period of the word, compared with C: -1, 0 or 1. */
static int compare(const int *w, int M, int C) {
    int row[17] = {0}, clock[4096], when[4096], n = 0;
    static _Thread_local int mark[4096], id;
    if (++id == 0) abort();
    for (;; n++) {
        int s = 0;
        for (int j = 1; j < M; j++) s = 2 * s + (row[j] - row[j - 1]);
        if (mark[s] == id) {
            long d = (long)(row[M - 1] - clock[s]) - (long)C * (n - when[s]);
            return d > 0 ? 1 : d < 0 ? -1 : 0;
        }
        mark[s] = id; clock[s] = row[M - 1]; when[s] = n;
        for (int i = 0; i < M; i++) {
            int t = row[0];
            row[M] = row[M - 1];
            for (int j = 0; j < M; j++) {
                t += j == w[i];
                if (row[j + 1] > t) t = row[j + 1];
                row[j] = t;
            }
        }
    }
}

static unsigned long long rec(int *w, int d, int used, int M, int C) {
    unsigned long long hits = 0;
    if (d == M) {
        int c = compare(w, M, C);
        if (c > 0) { puts("AN ORDER EXCEEDS THE BOUND"); exit(1); }
        return c == 0;
    }
    for (int k = 1; k < M; k++)
        if (!(used >> k & 1)) { w[d] = k; hits += rec(w, d + 1, used | 1 << k, M, C); }
    return hits;
}

int main(int argc, char **argv) {
    int top = argc > 1 ? atoi(argv[1]) : 10;
    if (top > 13) top = 13;
    for (int M = 3; M <= top; M++) {
        unsigned long long hits = 0;
        #pragma omp parallel for collapse(2) schedule(dynamic) reduction(+:hits)
        for (int a = 1; a < M; a++)
            for (int b = 1; b < M; b++)
                if (a != b) {
                    int w[17] = {0, a, b};
                    hits += rec(w, 3, 1 | 1 << a | 1 << b, M, (M + 1) / 2);
                }
        printf("%d %llu\n", M, hits * M);
        fflush(stdout);
    }
    return 0;
}
