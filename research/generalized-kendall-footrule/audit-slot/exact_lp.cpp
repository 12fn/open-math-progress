// Standalone exact rational simplex for the two homogeneous distance ratios.
// g++ -O3 -std=c++17 exact_lp.cpp -o exact_lp
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using Z = long long;
constexpr int N = 7, E = N*(N-1)/2, M = N*(N-1)*(N-2)/2+1;
using Row = array<Z,E+1>;
int edge[N][N];
void require(bool test, const char *why) {
    if (!test) { cerr << why << '\n'; exit(1); }
}

// Constraint row i means scale*basic[i] = a[i][e] - sum_j a[i][j]*nonbasic[j].
// Last row uses the same convention for the maximized objective.
// All initial slacks are feasible. Bland's rule handles ties at zero.
void solve(const vector<Row>& tri,int e,const Row& num,const Row& den) {
    int m = tri.size()+1;
    Row a[M+1];
    copy(tri.begin(),tri.end(),a);
    a[m-1]=den; a[m-1][e]=1;
    for(int j=0;j<=e;j++) a[m][j]=-num[j];
    int basic[M],nonbasic[E];
    iota(basic,basic+m,e); iota(nonbasic,nonbasic+e,0);
    Z scale=1;
    while(true) {
        int c=-1,r=-1;
        for(int j=0;j<e;j++)
            if(a[m][j]<0 && (c<0 || nonbasic[j]<nonbasic[c])) c=j;
        if(c<0) break;
        for(int i=0;i<m;i++) if(a[i][c]>0) {
            if(r<0) { r=i; continue; }
            Z u=a[i][e]*a[r][c], v=a[r][e]*a[i][c];
            if(u<v || (u==v && basic[i]<basic[r])) r=i;
        }
        require(r>=0,"unbounded ratio");
        Z pivot=a[r][c];
        // All entries are kept within +/-10^9. Each intermediate product
        // difference is thus bounded by 2*10^18, within signed 64 bits.
        for(int i=0;i<=m;i++) if(i!=r) {
            Z factor=a[i][c];
            if(factor==0 && scale==pivot) continue;
            for(int j=0;j<=e;j++) if(j!=c) {
                Z t=pivot*a[i][j]-factor*a[r][j];
                require(t%scale==0,"inexact division");
                Z v=t/scale;
                require(-1000000000<=v && v<=1000000000,"tableau limit");
                a[i][j]=v;
            }
            a[i][c]=-factor;
        }
        a[r][c]=scale;
        scale=pivot;
        swap(basic[r],nonbasic[c]);
    }
    // Record primal distances and dual prices of nonbasic slacks.
    // All numeric values (except row indices) have denominator scale.
    Row x{};
    for(int i=0;i<m;i++) if(basic[i]<e) x[basic[i]]=a[i][e];
    cout<<scale<<' '<<a[m][e];
    for(int j=0;j<e;j++) cout<<' '<<x[j];
    for(int j=0;j<e;j++) if(nonbasic[j]>=e && a[m][j])
        cout<<' '<<nonbasic[j]-e<<' '<<a[m][j];
    cout<<'\n';
}

int main() {
    ios::sync_with_stdio(false);
    for(int n=1;n<=N;n++) {
        int e=0;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) edge[i][j]=edge[j][i]=e++;
        // Rows sorted first by long side, then by intermediate vertex.
        vector<Row> tri;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=0;k<n;k++)
            if(k!=i && k!=j) {
                Row row{};
                row[edge[i][j]]=1;
                row[edge[i][k]]=row[edge[j][k]]=-1;
                tri.push_back(row);
            }
        vector<int> s(n), occupant(n);
        iota(s.begin(),s.end(),0);
        do {
            Row K{},T{};
            for(int i=0;i<n;i++) occupant[s[i]]=i;
            for(int i=0;i<n;i++) {
                for(int j=i+1;j<n;j++) if(s[i]>s[j]) K[edge[i][j]]++;
                int step=(s[i]>i ? 1 : -1);
                for(int x=i;x!=s[i];x+=step) T[edge[i][occupant[x]]]++;
            }
            for(int mode=0;mode<2;mode++) {
                for(int rank:s) cout<<rank+1;
                cout<<(mode ? " T/K " : " K/T ");
                if(mode) solve(tri,e,T,K); else solve(tri,e,K,T);
            }
        } while(next_permutation(s.begin(),s.end()));
    }
    return 0;
}
