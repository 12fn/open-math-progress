// This checker knows nothing about blocks, lifts, certificates, or their lengths.
// Vertex 2*i is u_i and vertex 2*i+1 is v_i. A missing colour has neighbour -1.
#include <array>
#include <cstddef>
#include <new>
#include <vector>

namespace {
struct Vertex {
    std::array<int, 5> to{-1, -1, -1, -1, -1};
    int colours[3]{};
    int degree = 0;
};
}

// Input is exactly n consecutive triples (rim, spoke, inner), one byte per colour.
// Result: 0 valid, 1 improper, 2 alternating path, 4 alternating cycle, 6 both.
// For 1, out[0..2] is a 2-walk and out[5] its colour. For 2, 4, or 6
// out[0..4] is the first witness and out[5..6] its first two colours.
// Negative codes are input, graph construction, or internal errors.
extern "C" int inspect_gp(int n, int k, const unsigned char* word,
                           std::size_t bytes, int* out) {
    if (!word || !out || n < 3 || n > 5000000 || k < 1 || k > (n-1)/2 ||
        bytes != 3u * n) return -1;
    for (std::size_t p = 0; p < bytes; ++p)
        if (word[p] >= 5) return -2;
    std::vector<Vertex> g;
    try { g.resize(2*n); } catch (const std::bad_alloc&) { return -3; }
    auto add = [&](int u, int v, int c) -> int {
        Vertex& row = g[u];
        if (u == v || row.degree == 3) return -4;
        for (int t : row.to) if (t == v) return -4;
        if (row.to[c] != -1) {
            out[0] = row.to[c]; out[1] = u; out[2] = v; out[5] = c;
            return 1;
        }
        row.to[c] = v;
        row.colours[row.degree++] = c;
        return 0;
    };
    for (int i = 0; i < n; ++i) {
        const int from[] = {2*i, 2*i, 2*i+1};
        const int to[] = {2*((i+1)%n), 2*i+1, 2*((i+k)%n)+1};
        for (int h = 0; h < 3; ++h) {
            int c = word[3*i+h];
            if (int r = add(from[h], to[h], c)) return r;
            if (int r = add(to[h], from[h], c)) return r;
        }
    }

    // For every middle vertex and every unordered pair of incident edges,
    // there is at most one way to complete an alternating walk in each
    // direction. Test both required incidences, even across index zero.
    int result = 0;
    for (int m = 0; m < 2*n; ++m) {
        const Vertex& row = g[m];
        if (row.degree != 3) return -5;
        for (int i = 0; i < 3; ++i) {
            int a = row.colours[i], b = row.colours[(i+1)%3];
            int l = row.to[a], r = row.to[b];
            int p = g[l].to[b], q = g[r].to[a];
            if (p == -1 || q == -1) continue;
            // p-l-m-r-q has colours b,a,b,a. Properness precludes
            // triangle returns. The only allowable identification is p=q.
            if (p == m || p == r || q == m || q == l) return -6;
            if (result == 0) {
                out[0] = p; out[1] = l; out[2] = m; out[3] = r; out[4] = q;
                out[5] = b; out[6] = a;
            }
            result |= (p == q ? 4 : 2);
        }
    }
    return result;
}
