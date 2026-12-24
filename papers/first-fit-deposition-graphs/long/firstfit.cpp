// First-fit deposition, long simulations. No proof in the paper uses these numbers.
//   firstfit path  n cars_per_site seed        height and mean density of the layers, sites 0..n-1 in a row
//   firstfit cycle n cars_per_site seed        the same on a cycle
//   firstfit centre n layers runs seed         density of the centre site of a path in single layers, blocks of layers
//   firstfit interval d points seed            uniform points on [0,1], two points of one layer have distance >= d
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
using std::vector;
static std::mt19937_64 gen;
static double unit() { return (double)(gen() >> 11) * 0x1p-53; }
static void fail(const char *why) { std::fprintf(stderr, "firstfit: %s\n", why); std::exit(1); }

// The layers that are still open for one site. up[r] leads to the lowest open layer >= r.
struct Open {
    vector<int> up;
    void reset(int size) { up.resize(size); for (int r = 0; r < size; r++) up[r] = r; }
    int find(int r) {
        int q = r;
        while (up[q] != q) q = up[q];
        while (up[r] != q) { int next = up[r]; up[r] = q; r = next; }
        return q;
    }
    void close(int r) { if (up[r] == r) up[r] = r + 1; }
};

struct Row {
    int n, size; bool ring; vector<Open> open; int height = 0;
    Row(int n_, int size_, bool ring_) : n(n_), size(size_), ring(ring_), open(n_) { reset(); }
    void reset() { for (auto &o : open) o.reset(size); height = 0; }
    int park(int x) {                       // returns the layer, counted from 0
        int r = open[x].find(0);
        if (r + 2 >= size) fail("too few layers reserved");
        open[x].close(r);
        if (x > 0) open[x - 1].close(r); else if (ring) open[n - 1].close(r);
        if (x < n - 1) open[x + 1].close(r); else if (ring) open[0].close(r);
        height = std::max(height, r + 1);
        return r;
    }
    int complete() { int low = size; for (auto &o : open) low = std::min(low, o.find(0)); return low; }
};

static void graph(bool ring, int n, long per, long seed) {
    gen.seed(seed);
    Row row(n, (int)(2.6 * per + 20 * std::sqrt((double)per) + 100), ring);
    vector<unsigned short> count(row.size, 0);
    std::printf("%s n=%d seed=%ld\n  cars per site t, height/t:", ring ? "cycle" : "path", n, seed);
    vector<long> stops; for (long t = per; t >= 1000; t /= 4) stops.push_back(t);
    std::reverse(stops.begin(), stops.end()); size_t k = 0;
    for (long i = 1; i <= per * n; i++) {
        count[row.park((int)(unit() * n))]++;
        if (k < stops.size() && i == stops[k] * n) std::printf("  %ld %.4f", stops[k++], (double)row.height * n / i);
    }
    int full = row.complete();
    std::printf("\n  first complete layers: %d\n  layers, cars per layer and site:", full);
    for (int a = 1000; 2 * a <= full; a *= 2) {
        long s = 0; for (int r = a; r < 2 * a; r++) s += count[r];
        std::printf("  %d-%d %.4f", a + 1, 2 * a, (double)s / a / n);
    }
    std::printf("\n");
}

static void centre(int n, int layers, int runs, long seed) {
    gen.seed(seed);
    Row row(n, (int)(1.6 * layers + 40 * std::sqrt((double)layers) + 200), false);
    vector<int> hit(row.size, 0);
    for (int k = 0; k < runs; k++) {
        row.reset();
        do { for (int j = 0; j < 4 * n; j++) { int x = (int)(unit() * n), r = row.park(x); if (x == n / 2) hit[r]++; } } while (row.complete() < layers);
    }
    // blocks of layers [a,b] with b about 1.25 a
    for (int a = 1; a <= layers;) {
        int b = std::min(layers, std::max(a, (int)(a * 1.25)));
        double s = 0; for (int r = a; r <= b; r++) s += hit[r - 1];
        double p = s / runs / (b - a + 1);
        std::printf("%d %d %d %.5f\n", n, a, b, p);
        a = b + 1;
    }
}

static void interval(double d, long points, long seed) {
    gen.seed(seed);
    int cells = (int)std::ceil(1 / d - 1e-9), size = (int)(1.35 * d * points + 30 * std::sqrt((double)points * d) + 200);
    // Points in one cell of length d are in different layers. Position -9 means empty.
    vector<vector<double>> at(cells + 2, vector<double>(size, -9.0));
    vector<Open> open(cells + 2); for (auto &o : open) o.reset(size);
    int height = 0; std::printf("interval d=%g seed=%ld\n  points n, layers/(n d):", d, seed);
    vector<long> stops; for (double z = points; z >= 1000; z /= std::sqrt(10.0)) stops.push_back(std::lround(z));
    std::reverse(stops.begin(), stops.end()); size_t k = 0;
    for (long i = 1; i <= points; i++) {
        double x = unit(); int c = std::min(cells - 1, (int)(x / d)) + 1;
        double lo = (c - 1) * d, hi = std::min(1.0, c * d);
        for (int r = open[c].find(0);; r = open[c].find(r + 1)) {
            if (r + 2 >= size) fail("too few layers reserved");
            double left = at[c - 1][r] + d, right = at[c + 1][r] < 0 ? 9.0 : at[c + 1][r] - d;
            if (std::max(left, lo) > std::min(right, hi)) { open[c].close(r); continue; }    // no room for this cell any more
            if (x < left || x > right) continue;
            at[c][r] = x; open[c].close(r); height = std::max(height, r + 1); break;
        }
        if (k < stops.size() && i == stops[k]) { std::printf("  %ld %.4f", i, height / (i * d)); k++; }
    }
    std::printf("\n");
}

int main(int argc, char **argv) {
    if (argc == 5 && !std::strcmp(argv[1], "path")) graph(false, std::atoi(argv[2]), std::atol(argv[3]), std::atol(argv[4]));
    else if (argc == 5 && !std::strcmp(argv[1], "cycle")) graph(true, std::atoi(argv[2]), std::atol(argv[3]), std::atol(argv[4]));
    else if (argc == 6 && !std::strcmp(argv[1], "centre")) centre(std::atoi(argv[2]), std::atoi(argv[3]), std::atoi(argv[4]), std::atol(argv[5]));
    else if (argc == 5 && !std::strcmp(argv[1], "interval")) interval(std::atof(argv[2]), std::atol(argv[3]), std::atol(argv[4]));
    else fail("see the first lines of firstfit.cpp for the arguments");
}
