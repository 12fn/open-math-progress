/* Reads a word of 0s and 1s from standard input and counts its abelian squares and their types,
   trying every start and every half length. Uses nothing about the construction. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int n = 0, c, cap = 1 << 20, *ones = calloc(cap, sizeof *ones);
    while ((c = getchar()) == '0' || c == '1') {
        if (n + 1 == cap) return 1;
        ones[n+1] = ones[n] + c - '0'; n++;
    }
    int *seen = calloc(n + 1, sizeof *seen);        /* seen[a] = last half length with a ones in each half */
    long long types = 0, squares = 0;
    for (int h = 1; 2*h <= n; h++)
        for (int i = 0; i + 2*h <= n; i++) {
            int a = ones[i+h] - ones[i];
            if (ones[i+2*h] - ones[i+h] != a) continue;
            squares++;
            if (seen[a] != h) { seen[a] = h; types++; }
        }
    printf("length %d: %lld occurrences of abelian squares, %lld types, types/n^1.5 = %.4f\n", n, squares, types, types / pow(n, 1.5));
    return 0;
}
