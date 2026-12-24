// All 0-1 matrices of order M <= 5 that are connected in the sense of Palacios (irreducible, and F(I) meets F(complement of I)).
// Counts the matrices for which the number of positive entries falls from one power to the next, and the largest exponent.
// g++ -O2 -o order5 order5.cpp && ./order5 5        (a few seconds, one thread)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
int main(int argc, char **argv) {
    int m = argc > 1 ? atoi(argv[1]) : 5;
    if (m < 1 || m > 5) return 1;
    const int all = (1 << m) - 1;
    uint64_t connected = 0, falling = 0, symmetric = 0, twice = 0, full_diagonal[6] = {0}, size[26] = {0}, step[40] = {0};
    int longest = 0;
    for (uint64_t x = 0; x < (1ull << (m * m)); x++) {
        int row[5], F[32];
        bool ok = true;
        F[0] = 0;
        for (int i = 0; i < m; i++) row[i] = x >> (m * i) & all;
        for (int s = 1; s <= all; s++) F[s] = F[s & (s - 1)] | row[__builtin_ctz(s)];
        if (F[all] != all) continue;
        for (int s = 1; s < all && ok; s++) ok = (F[s] & F[all ^ s]) && (F[s] & ~s);
        if (!ok || (m == 1 && !row[0])) continue;
        connected++;
        int p[5], before = 0, falls = 0, n = 1, zeros = 0;
        bool sym = true;
        for (int i = 0; i < m; i++) {
            p[i] = row[i];
            before += __builtin_popcount(p[i]);
            zeros += !(row[i] >> i & 1);
            for (int j = 0; j < i; j++) sym = sym && (row[i] >> j & 1) == (row[j] >> i & 1);
        }
        for (; before < m * m; n++) {
            int now = 0;
            for (int i = 0; i < m; i++) p[i] = F[p[i]], now += __builtin_popcount(p[i]);
            if (now < before) falls++, size[before - now]++, step[n]++;
            before = now;
        }
        if (n > longest) longest = n;
        if (falls) falling++, symmetric += sym, full_diagonal[zeros]++;
        if (falls > 1) twice++;
    }
    printf("order %d: %llu connected, %llu with a fall (%llu of them symmetric, %llu fall twice), largest exponent %d\n", m,
           (unsigned long long)connected, (unsigned long long)falling, (unsigned long long)symmetric, (unsigned long long)twice, longest);
    for (int d = 1; d < 26; d++) if (size[d]) printf("  falls by %d: %llu\n", d, (unsigned long long)size[d]);
    for (int n = 1; n < 40; n++) if (step[n]) printf("  falls from power %d to %d: %llu\n", n, n + 1, (unsigned long long)step[n]);
    for (int z = 0; z <= m; z++) if (full_diagonal[z]) printf("  with %d zeros on the diagonal: %llu\n", z, (unsigned long long)full_diagonal[z]);
}
