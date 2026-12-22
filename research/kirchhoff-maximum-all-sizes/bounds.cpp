// Exhaustive upper bounds, with integral ceilings. See proof.md section 5.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <limits>

using Integer = long long;
static_assert(std::numeric_limits<Integer>::digits >= 63);
static_assert(std::numeric_limits<int>::digits >= 31);
constexpr int limit = 120;
Integer side[limit][limit], internal[limit][limit], external[limit];
int n, H;

Integer ceiling(Integer a, Integer b) {
    assert(a >= 0 && b > 0);
    return (a+b-1)/b;
}

// Charge for one ladder viewed toward a component of mass t.
// k counts cell-tree edges. An external segment may be a dummy.
Integer ladder(int t, int k, bool terminal) {
    int l = terminal ? k : k-1;
    int U = k+2;
    Integer result = ceiling(n*((2*l+1)*U+2*l), 2);
    for (int j=0; j<2*l; ++j) {
        int d = 4*(H-t)+4+2*(j+1);
        int den = (j%2) ? j/2+1 : l-j/2;
        int num = (terminal && j%2) ? l+1 : l+2;
        assert(d > 0 && d < n);
        result += ceiling(d*(n-d)*num, 2*den);
    }
    return result;
}

int weight(int t, int k) {
    return (k+2)*(1+(k==1 && t>k));
}

// (t,k), (u,j), (v,i) are the three (side mass, segment length) pairs.
Integer node(int t, int k, int u, int j, int v, int i) {
    int a=4*t+2, b=4*u+2, c=4*v+2;
    int x=weight(t,k), y=weight(u,j), z=weight(v,i);
    Integer p=a*b+a*c+b*c;
    return ceiling(p*(24*((k+1)*(j+1)*(i+1)+1)+x+y+z)
                   +3*(a*b*z+a*c*y+b*c*x),36);
}

Integer child(int t, int k) {
    if (t == k) return external[k];
    assert(side[t-k][k] > 0);
    return internal[t][k]+side[t-k][k];
}

Integer upper_bound() {
    for (int t=0; t<=H; ++t) {
        external[t]=ladder(t,t,true);
        for (int k=1; k<t; ++k) internal[t][k]=ladder(t,k,false);
    }
    // side[s][k] includes the node and all its descendants but omits
    // the parent ladder of length k. The descendants use mass s.
    for (int s=1; s<=H-2; ++s) {
        for (int k=1; k<H-s; ++k) {
            Integer best=0;
            for (int v=0; v<=s/2; ++v) {
                int u=s-v;
                for (int j=1; j<=u; ++j) {
                    for (int i=(v>0); i<=v; ++i) {
                        Integer value=node(H-s,k,u,j,v,i)+child(u,j)+child(v,i);
                        best=std::max(best,value);
                    }
                }
            }
            side[s][k]=best;
        }
    }
    // Cut at any internal segment. Its length is k and its far side has mass u.
    Integer best=0;
    for (int k=1; k<=H-2; ++k) {
        for (int s=1; s<H-k; ++s) {
            int u=H-k-s;
            best=std::max(best,side[s][k]+internal[k+u][k]+side[u][k]);
        }
    }
    return best;
}

int main() {
    for (H=5; H<limit; ++H) {
        n=4*H+6;
        std::cout << H+1 << ' ' << upper_bound() << '\n';
    }
}
