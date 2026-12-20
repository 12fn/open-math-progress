// Exhaustive traversal of all embedded rooted words with n <= 15.
// Input is the compact transition table already checked by check.py.
// The first cell is a leaf, modelled by S. E, A, S, R, F have codes 0..4.
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

constexpr int N = 15, W = 2*N+5, center = (W/2)*(W+1);
constexpr int delta[6] = {W,1,1-W,-W,-1,W-1};
constexpr char names[] = "EASRF";
bool occupied[W*W];
int positionInWord[N], symbol[N];
long long rooted[N+1], orbitTotal[N+1];
struct Bin { long long count = 0; string sample; };
map<array<int,4>, Bin> census;
vector<string> two;

struct Entry { int state, cost; };
struct Machine {
    Entry unary[11][3], binary[11][11];
    void read(int n) {
        auto get=[](Entry &e) { cin >> e.state >> e.cost; };
        for (int a=0;a<n;a++) for (auto &e:unary[a]) get(e);
        for (int a=0;a<n;a++) for (int b=0;b<n;b++) get(binary[a][b]);
        assert(cin);
    }
    int evaluate(int n) const {
        Entry stack[N];
        int size=0;
        for (int k=n-1;k>=0;k--) {
            int z=symbol[k];
            if (z==0) { stack[size++]={0,1}; continue; }
            assert(size>=1);
            Entry left=stack[--size], out;
            if (z==4) {
                assert(size>=1);
                Entry right=stack[--size];
                out=binary[left.state][right.state];
                out.cost+=right.cost;
            } else out=unary[left.state][z-1];
            out.cost+=left.cost;
            stack[size++]=out;
        }
        assert(size==1);
        return stack[0].cost + (stack[0].state==3 ? 0 : 1);
    }
} ordinary, independent;

// Compare a leaf-rooted reading (in either orientation) with the generated
// preorder. The incoming direction d points from the parent to this cell.
int compareReading(int site, int d, int sign, int &index) {
    int a=(d+6+sign)%6, r=(d+6-sign)%6;
    bool A=occupied[site+delta[a]], S=occupied[site+delta[d]], R=occupied[site+delta[r]];
    assert(!S || (!A && !R));
    int z=A ? (R ? 4 : 1) : S ? 2 : R ? 3 : 0;
    int diff=z-symbol[index++];
    if (diff) return diff;
    if (A) {
        diff=compareReading(site+delta[a],a,sign,index);
        if (diff) return diff;
    }
    if (S) return compareReading(site+delta[d],d,sign,index);
    if (R) return compareReading(site+delta[r],r,sign,index);
    return 0;
}

void visit(int n) {
    rooted[n]++;
    int ties=0, leaves=0;
    for (int j=0;j<n;j++) {
        if (j && symbol[j]!=0) continue;
        ++leaves;
        int site=positionInWord[j], d=0;
        while (d<6 && !occupied[site+delta[d]]) ++d;
        assert(d<6);
        for (int sign : {1,-1}) {
            int index=1;
            int order=compareReading(site+delta[d],d,sign,index);
            if (order<0) return;
            if (order==0) { assert(index==n); ++ties; }
        }
    }
    assert(ties>0 && (2*leaves)%ties==0);
    orbitTotal[n]+=2*leaves/ties;
    int g=ordinary.evaluate(n), i=independent.evaluate(n);
    assert(g<=i && 7*(i-g)<=n-1);
    assert(8*(i-g)+3*(leaves-2)<=2*(n-1));
    Bin &bin=census[{n,leaves-2,g,i}];
    if (bin.count++==0 || i-g==2) {
        string word;
        for (int k=0;k<n;k++) word+=names[symbol[k]];
        if (bin.count==1) bin.sample=word;
        if (i-g==2) two.push_back(word);
    }
}

// Pending child sites in preorder, stored in the active recursive frames.
struct Need { int site, d; const Need* next; };

void enumerate(int n, const Need *todo, int pending) {
    if (!todo) { assert(!pending); visit(n); return; }
    int site=todo->site, d=todo->d;
    if (occupied[site]) return;
    int contacts=0;
    for (int offset:delta) contacts+=occupied[site+offset];
    if (contacts!=1) return; // parent is already present
    positionInWord[n]=site;
    occupied[site]=true;
    symbol[n]=0;
    enumerate(n+1,todo->next,pending-1);
    if (n+pending+1<=N) {
        for (int z=1;z<=3;z++) {
            int e=(d+8-z)%6;
            Need child{site+delta[e],e,todo->next};
            symbol[n]=z;
            enumerate(n+1,&child,pending);
        }
    }
    if (n+pending+2<=N) {
        int a=(d+1)%6, r=(d+5)%6;
        Need right{site+delta[r],r,todo->next};
        Need left{site+delta[a],a,&right};
        symbol[n]=4;
        enumerate(n+1,&left,pending+1);
    }
    occupied[site]=false;
}

int main() {
    ordinary.read(8);
    independent.read(11);
    assert(ordinary.evaluate(1)==2 && independent.evaluate(1)==2);
    census[{1,0,2,2}]={1,"E"};
    positionInWord[0]=center;
    occupied[center]=true;
    symbol[0]=2;
    Need first{center+delta[0],0,nullptr};
    enumerate(1,&first,1);
    cout << "# distinct rooted words, n=2..15\n";
    for (int n=2;n<=N;n++) {
        assert(rooted[n]==orbitTotal[n]);
        cout << rooted[n] << (n==N?'\n':' ');
    }
    cout << "# n branches gamma i count first_word\n";
    for (auto &[key,bin]:census) {
        for (int field:key) cout << field << " ";
        cout << bin.count << " " << bin.sample << "\n";
    }
    cout << "# all words of gap two, one per orbit\n";
    for (const auto &word : two) cout << word << "\n";
}
