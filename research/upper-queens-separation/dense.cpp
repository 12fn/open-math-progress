// Larger exhaustive checks. Compile with g++ -O3 -std=c++17.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Board = __uint128_t;
using Lines = uint64_t;
constexpr Board bit = 1;
int n, m, high;
long long total, winners;
Board example;
vector<int> nextrow[1024][6];
Lines lines[10][1024];

int pop(Board a) {
    return __builtin_popcountll(a) + __builtin_popcountll(a>>64);
}
int first(Board a) {
    return uint64_t(a) ? __builtin_ctzll(a) : 64+__builtin_ctzll(a>>64);
}
// Exact hitting set, branching on an entire unsatisfied gap.
int solve(const Board *g, int count) {
    if (!count) return 0;
    int best = count;
    Board sub[100];
    for (Board choices=g[0]; choices; choices&=choices-1) {
        Board p = choices & -choices;
        int len=0;
        for(int j=1;j<count;j++) if (!(g[j]&p)) sub[len++]=g[j];
        best=min(best,1+solve(sub,len));
    }
    return best;
}

int cost(Board board) {
    Board forced=0, pending[100];
    int size=0;
    // Scan in four forward directions, stopping at the first queen.
    for(Board q=board;q;q&=q-1) {
        int pos=first(q);
        for(int d=0;d<4;d++) {
            int dr=d!=0, dc=d==0 ? 1 : d-2;
            Board gap=0;
            for(int i=pos/n+dr,j=pos%n+dc;i<n && j>=0 && j<n;i+=dr,j+=dc) {
                Board p=bit<<(i*n+j);
                if (board&p) {
                    assert(gap);
                    if (!(gap&(gap-1))) forced|=gap;
                    else pending[size++]=gap;
                    break;
                }
                gap|=p;
            }
        }
    }
    int len=0;
    for(int i=0;i<size;i++) if (!(forced&pending[i])) pending[len++]=pending[i];
    if (pop(forced)+len<high) return -1;
    sort(pending,pending+len,[](Board a,Board b){return pop(a)<pop(b);});
    // Any two intersecting gaps can share a pawn. A greedy pairing
    // supplies an upper bound before the exact search.
    Board used=0;
    int bound=pop(forced)+len;
    for(int i=0;i<len && bound>=high;i++) if (!(used>>i&1)) {
        for(int j=i+1;j<len;j++) if (!(used>>j&1) && (pending[i]&pending[j])) {
            used|=bit<<j;
            --bound;
            break;
        }
    }
    if (bound<high) return -1;
    return pop(forced)+solve(pending,len);
}

void visit(int r,int prev,int left,Board board,Lines seen) {
    if (left==0) {
        ++total;
        // One pawn per consecutive pair gives this upper bound.
        if (4*m-__builtin_popcountll(seen)<high) return;
        int value=cost(board);
        if(value>high) {high=value; winners=0;}
        if(value==high) {++winners; example=board;}
        return;
    }
    int low=max(0,left-((n-r)/2)*(n/2));
    if(r==n || low>n/2) return;
    for (int t=min(n/2,left); t>=low; --t)
        for (int row:nextrow[prev][t])
            visit(r+1,row,left-t,board|(Board(row)<<(n*r)),seen|lines[r][row]);
}

int main() {
    cout<<"n m legal maximum maximizers example"<<endl;
    for (int side : {4,6,8,10}) {
        n=side;
        for(auto &by_size:nextrow) for(auto &v:by_size) v.clear();
        for(int row=0;row<(1<<n);row++) if (!(row&(row<<1))) {
            for(int prev=0;prev<(1<<n);prev++)
                if (!(row&(prev|(prev<<1)|(prev>>1))))
                    nextrow[prev][__builtin_popcount(row)].push_back(row);
            for(int i=0;i<n;i++) {
                Lines L=0;
                for(int j=0;j<n;j++) if(row>>j&1)
                    L|= (1ULL<<i) | (1ULL<<(n+j)) | (1ULL<<(2*n+i+j))
                       | (1ULL<<(4*n+i-j+n-1));
                lines[i][row]=L;
            }
        }
        for(int d=0;d<=(n==10 ? 0 : 2);d++) {
            m=n*n/4-d;
            high=0; total=winners=0;
            // Seed with a legal placement. Verify its cost, no formula assumed.
            Board grid=0;
            for(int r=0;r<n;r+=2) for(int c=0;c<n;c+=2)
                if (!(d>=1 && !r && !c) && !(d==2 && r==n-2 && c==n-2))
                    grid|=bit<<(r*n+c);
            high=cost(grid);
            visit(0,0,m,0,0);
            assert(winners);
            cout<<n<<" "<<m<<" "<<total<<" "<<high<<" "<<winners<<" ";
            for(int i=0;i<n*n;i++) {
                if(i && i%n==0) cout<<"/";
                cout<<((example>>i&1) ? 'Q' : '.');
            }
            cout<<endl;
        }
    }
}
