// Companion-cache work vectors and four potential columns.
#include <algorithm>
#include <array>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using S = array<unsigned char, 24>;
struct Hash {
  size_t operator()(S const &s) const {
    size_t h = 1;
    for (auto a : s)
      h = (h ^ a) * 1099511628211ULL;
    return h;
  }
};
int main() {
  int dist[24][24] = {}, perm[3][24], mirror[24];
  // bits encoding main contents, most significant type 2, low bit type 0. x/8
  // is absent type.
  for (int x = 0; x < 24; x++) {
    for (int y = 0; y < 24; y++) {
      int z = (x ^ y) & 7;
      dist[x][y] = __builtin_popcount(z) + 2;
      for (int t = 0; t < 3; t++)
        if (t != x / 8 && t != y / 8 && !(z >> t & 1))
          dist[x][y]--;
    }
    for (int a = 0; a < 3; a++) {
      int u = x / 8, v = x % 8;
      if (!a)
        v ^= 1;
      else {
        if (u == a)
          u = 0;
        else if (!u)
          u = a;
        if ((v ^ (v >> a)) & 1)
          v ^= 1 + (1 << a);
      }
      perm[a][x] = 8 * u + v;
    }
    mirror[x] = 8 * (x / 8 ? (3 - x / 8) : 0) + (x & 1) + ((x & 2) << 1) +
                ((x & 4) >> 1);
  }
  unordered_map<S, int, Hash> ids;
  vector<array<int, 4>> g;
  vector<S> vs(1);
  ids[vs[0]] = 0;
  for (size_t i = 0; i < vs.size(); i++) {
    S y, z, z2;
    y.fill(100);
    for (int x = 0; x < 24; x++)
      if (x / 8 || x & 1)
        for (int k = 0; k < 24; k++)
          y[k] = min<int>(y[k], vs[i][x] + dist[x][k]);
    int d = *min_element(y.begin(), y.end());
    array<int, 4> row = {0, 0, 0, d};
    for (int a = 0; a < 3; a++) {
      for (int x = 0; x < 24; x++)
        z[perm[a][x]] = y[x] - d;
      for (int x = 0; x < 24; x++)
        z2[x] = z[mirror[x]];
      z = min(z, z2);
      auto [it, fresh] = ids.emplace(z, vs.size());
      if (fresh)
        vs.push_back(z);
      row[a] = it->second;
    }
    g.push_back(row);
    if (vs.size() > 3000000) {
      cerr << "state limit\n";
      return 1;
    }
  }
  cerr << vs.size() << " states" << endl;
  vector<int> h(g.size());
  vector<vector<int>> cert;
  for (auto [p, q] :
       vector<pair<int, int>>{{87, 20}, {9, 2}, {19, 4}, {5, 1}}) {
    fill(h.begin(), h.end(), 0);
    bool change = true;
    int iter = 0;
    while (change && iter++ < 300) {
      change = false;
      for (int i = int(g.size()) - 1; i >= 0; i--) {
        auto [a, b, c, d] = g[i];
        int w = p * d - q + max({h[a], h[b], h[c]});
        if (w > h[i]) {
          h[i] = w;
          change = true;
        }
      }
    }
    if (change)
      return 2;
    for (size_t i = 0; i < g.size(); ++i)
      for (int a = 0; a < 3; ++a)
        if (h[i] < h[g[i][a]] + p * g[i][3] - q)
          return 3;
    cert.push_back(h);
    cerr << p << "/" << q << " verified=" << !change << " rounds=" << iter
         << " H(0)=" << h[0] << endl;
  }

  for(size_t i=0; i<vs.size(); ++i) {
    for(auto x:vs[i]) cout << int(x);
    for(auto const &column: cert) cout << ' ' << column[i];
    cout << '\n';
  }
}
