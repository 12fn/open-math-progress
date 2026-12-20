// Exhaust every subset starting at the left end of a shortest circular gap.
// No multiplier action, reflection assumption or table lookup.
#include <cstdio>
#include <cstdlib>

struct Test {
    int n, k, cap;
    int point[7]{};
    int multiplicity[180]{};
    int type = 0;
    bool change(int d, int delta) {
        if (!multiplicity[d]) ++type;
        multiplicity[d] += delta;
        if (!multiplicity[d]) --type;
        return multiplicity[d] <= 2;
    }

    void extend(int size, int step) {
        if (size == k) {
            std::fprintf(stderr, "counterexample at %d:", n);
            for (int i = 0; i < k; ++i) std::fprintf(stderr, " %d", point[i]);
            std::fprintf(stderr, "\n");
            std::exit(1);
        }
        // Each remaining gap, including the wrap, is at least step.
        int upper = n - (k - size) * step;
        if (size == 1) upper = step;
        for (int p = point[size-1]+step; p <= upper; ++p) {
            int i = 0;
            bool good = true;
            while (good && i < size) {
                int d = p - point[i++];
                bool forward = change(d, 1);
                bool reverse = change(n-d, 1);
                good = forward && reverse && type <= 2*cap;
            }
            if (good) {
                point[size] = p;
                extend(size+1, step);
            }
            while (i) {
                int d = p - point[--i];
                change(n-d, -1);
                change(d, -1);
            }
        }
    }

    void verify() {
        for (int step = 1; step*k <= n; ++step) extend(1, step);
        if ((cap+1)*(k == 7 ? 7 : 10) <= n/2) std::abort();
        std::printf("%d weight %d: no word with <= %d directed differences\n",
                    n, k, 2*cap);
        std::fflush(stdout);
    }
};

int main() {
    for (int n = 173; n <= 179; ++n) Test{n,6,8}.verify();
    for (int n = 163; n <= 167; ++n) Test{n,7,11}.verify();
}
