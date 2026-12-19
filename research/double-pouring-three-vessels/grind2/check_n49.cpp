// Section 19. Check one triple by splitting at the first loss from vessel 1.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;

using Z = __int128;
constexpr long long total = 2048LL * 688650664411LL;

// Consume the very first step of the prefix. J and T are powers of two.
bool prefix(Z J, Z T, Z m, Z W) {
    if (W < 0 || W > T*(J-1)) return false;
    if (J == 1 || T == 1) return true;
    // Pair step: strip the leading bit of m from every subsequent digit.
    Z half = T/2, base = m >= half ? half : 0;
    if (prefix(J, half, m-base, W-base*(J-1))) return true;
    // First vessel doubles: strip the digit 0 or T and shift the weights.
    return W%2 == 0 && (prefix(J/2, T, m, W/2) ||
                        prefix(J/2, T, m, (W-T)/2));
}

struct Line {
    Z b, d;  // b + d*W
    Line twice() const { return {2*b, 2*d}; }
    Line operator-(Line other) const { return {b-other.b, d-other.d}; }
};

struct Search {
    Z J, T, m;

    void target(Z W) const {
        if (prefix(J, T, m, W)) throw runtime_error("possible tie");
    }

    // All three contents are affine in the same integer W on [lo, hi].
    void suffix(array<Line,3> v, Z lo, Z hi, int left) const {
        for (int i = 0; i < 3; ++i) {
            Line p = v[(i+1)%3], q = v[(i+2)%3];
            if (p.d > q.d) swap(p,q);
            Line gap = q-p;
            if (gap.b + gap.d*lo > 0) {
                if (left) suffix({v[i],p.twice(),gap}, lo, hi, left-1);
            } else if (gap.b + gap.d*hi < 0) {
                if (left) suffix({v[i],q.twice(),p-q}, lo, hi, left-1);
            } else {
                if (!gap.d) throw runtime_error("identical lines");
                // The root is in [lo,hi], so division rounds down.
                Z w = -gap.b/gap.d;
                bool tie = gap.b + gap.d*w == 0;
                if (tie) target(w);
                if (left && lo <= w-tie)
                    suffix({v[i],q.twice(),p-q}, lo, w-tie, left-1);
                if (left && w < hi)
                    suffix({v[i],p.twice(),gap}, w+1, hi, left-1);
            }
        }
    }
};

void verify(Z a, Z b, Z c, int depth) {
    Z n = a+b+c;
    for (int j = 0; j <= depth; ++j) {
        Z J = Z(1)<<j, x = a*J, s = n-x;
        if (s < 2) break;
        for (int k = 0; j+k <= depth; ++k) {
            Z T = Z(1)<<k, maxW = T*(J-1);
            int left = depth-j-k;
            for (Z start : {b,c}) {
                // 1 <= y = T*start - m*s - a*W <= s-1
                Z first = max(Z(0), (T*start-a*maxW)/s);
                Z last = min(T-1, (T*start-1)/s);
                for (Z m = first; m <= last; ++m) {
                    Search search{J,T,m};
                    Z V = T*start-m*s;
                    if (x < s && (V-x)%a == 0) search.target((V-x)/a);
                    if (s%2 == 0 && (V-s/2)%a == 0) search.target((V-s/2)/a);
                    if (!left) continue;
                    // 1 <= V-a*W < min(x,s), then double y against x.
                    Z lo = max(Z(0), (V-min(x,s)+a)/a);
                    Z hi = min(maxW, (V-1)/a);
                    if (lo <= hi) {
                        Line y{V,-a};
                        search.suffix({Line{x,0}-y, y.twice(), Line{s,0}-y},
                                      lo, hi, left-1);
                    }
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    long long a,b,c;
    if (argc != 2) return 1;
    ifstream input(argv[1]);
    string extra;
    if (!(input >> a >> b >> c) || (input >> extra) ||
        min({a,b,c}) <= 0 || Z(a)+b+c != total) {
        cerr << "Invalid N=49 triple\n";
        return 1;
    }
    try {
        verify(a,b,c,48);
    } catch (const runtime_error& error) {
        cerr << "Rejected N=49 triple: " << error.what() << '\n';
        return 1;
    }
    cout << "Verified 48-safe triple of sum " << total << '\n';
    return 0;
}
