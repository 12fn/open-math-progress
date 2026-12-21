// Standalone replay checker for the nonexistence of symmetric examples at 28.
// Build with C++20. No dependencies on the search implementation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;

void need(bool ok, const char *why) {
    if (!ok) throw runtime_error(why);
}
using Set = uint32_t;
using Word = uint64_t;
constexpr int n = 28;
constexpr Set bit(int i) { return Set(1) << i; }
int p,f,l,d,m;  // prime, fixed, attached, inverted, mobile
long long shapes, trials, passed, branches;
int stepPoint[n];
Set rotateSet(Set a) {
    Set b = 0;
    for (; a; a &= a-1) b |= bit(stepPoint[countr_zero(a)]);
    return b;
}

// Exact cover by dense bit vectors indexed by candidate block orbits.
// For each column j, incidence[j] says which rows cover j.
constexpr int C = 160, W = 32;
using Bits = array<Word,W>;
Bits incidence[C];
struct Row { int size, col[6]; };
Row entries[64*W];
int columns, words;

bool partition(int k, const int *todo, const Bits &live) {
    if (k == 0) return true;
    ++branches;
    int best = 64*W+1, chosen = -1;
    for (int t=0; t<k; ++t) {
        int j=todo[t], ways=0;
        for (int b=0; b<words; ++b)
            ways += popcount(live[b] & incidence[j][b]);
        if (ways < best) {
            if (ways == 0) return false;
            best=ways; chosen=j;
        }
    }
    for (int b=0; b<words; ++b) {
        Word choices = live[b] & incidence[chosen][b];
        for (; choices; choices &= choices-1) {
            const Row &r=entries[64*b+countr_zero(choices)];
            Bits next=live;
            bool done[C]={};
            for (int h=0; h<r.size; ++h) {
                int j=r.col[h];
                done[j]=true;
                for (int u=0; u<words; ++u) next[u] &= ~incidence[j][u];
            }
            int rest[C], left=0;
            for (int t=0; t<k; ++t) if (!done[todo[t]]) rest[left++]=todo[t];
            if (partition(left,rest,next)) return true;
        }
    }
    return false;
}

void checkBlocks(const Set *G) {
    int column[n][n];
    Set larger[n]={};
    columns=0;
    // Mark the pairs occurring in at least one neighbourhood.
    Set together[n]={};
    for (int i=0; i<n; ++i) {
        Set line=bit(i)|G[i];
        for (Set s=line; s; s&=s-1) together[countr_zero(s)] |= line;
        fill(column[i],column[i]+n,-1);
    }
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        if (together[i]&bit(j)) continue;
        larger[i]|=bit(j);
        if (column[i][j]!=-1) continue;
        Set pair=bit(i)|bit(j);
        for (int t=0; t<p; ++t) {
            column[countr_zero(pair)][bit_width(pair)-1]=columns;
            pair=rotateSet(pair);
        }
        ++columns;
    }
    need(columns<=C,"column capacity");
    fill(incidence,incidence+columns,Bits{});
    int rows=0;
    // All K4s, enumerated by successively intersecting higher neighbours.
    for (int a=0; a<n; ++a)
    for (Set sb=larger[a]; sb; sb&=sb-1) {
        int b=countr_zero(sb);
        for (Set sc=sb&larger[b]; sc; sc&=sc-1) {
            int c=countr_zero(sc);
            for (Set se=sc&larger[c]; se; se&=se-1) {
                int e=countr_zero(se);
                Set start=bit(a)|bit(b)|bit(c)|bit(e);
                // Keep the lexicographically first translate in the orbit.
                Set s=rotateSet(start);
                bool ok=true;
                while (s!=start) {
                    if (s & bit(countr_zero(s^start))) { ok=false; break; }
                    s=rotateSet(s);
                }
                if (!ok) continue;
                // A full orbit is legal iff no pair repeats among its blocks.
                // Two distinct translates repeat a pair iff they meet in >=2.
                for (s=rotateSet(start); s!=start; s=rotateSet(s))
                    if (popcount(start&s)>=2) { ok=false; break; }
                if (!ok) continue;
                need(rows<64*W,"row capacity");
                Row &r=entries[rows];
                r.size=0;
                int labels[]={column[a][b],column[a][c],column[a][e],
                              column[b][c],column[b][e],column[c][e]};
                for (int j:labels) {
                    need(j>=0,"missing column");
                    Word &w=incidence[j][rows/64];
                    Word h=Word(1)<<(rows%64);
                    if (!(w&h)) r.col[r.size++]=j;
                    w |= h;
                }
                ++rows;
            }
        }
    }
    words=(rows+63)/64;
    int all[C];
    iota(all,all+columns,0);
    Bits live;
    live.fill(~Word(0)); // unused tail bits are absent from every incidence vector
    need(!partition(columns,all,live),"INVARIANT COVER FOUND");
}

// Construct the graph for a given set of shifts. The common-neighbour
// test includes all pairs, even pairs that are edges.
struct Link { int a,b; bool tree; };
vector<Link> links;
using Graph = array<Set,n>;
bool insertEdge(Graph &g, int a, int b) {
    if (a==b || (g[a]&bit(b))) return false;
    g[a]|=bit(b); g[b]|=bit(a); return true;
}
void develop(size_t at, const Graph &g) {
    if (at==links.size()) {
        ++trials;
        for (int i=0; i<n; ++i) {
            need(popcount(g[i])==3,"wrong degree");
            for (int j=0; j<i; ++j)
                if (popcount(g[i]&g[j]) > ((g[i]&bit(j)) ? 0 : 1)) return;
        }
        ++passed;
        checkBlocks(g.data());
        return;
    }
    auto [a,b,tree]=links[at];
    for (int s=0; s<(tree ? 1 : p); ++s) {
        Graph h=g;
        bool simple=true;
        for (int j=0; j<p; ++j)
            if (!insertEdge(h,a*p+j,b*p+(j+s)%p)) { simple=false; break; }
        if (simple) develop(at+1,h);
    }
}

// T is the upper triangle of an adjacency array with loops counted once.
constexpr int M=14;
using Table=array<array<unsigned char,M>,M>;
Table T;
int A(int i,int j) { return T[min(i,j)][max(i,j)]; }
int kind(int i) { return i<l ? i : (i<l+d ? l : l+1); }

// Hashing only locates potential duplicates. Each dismissal has to pass
// a complete check of a kind-preserving permutation, including loops.
struct Saved { Table table; array<Word,M> hash; };
unordered_multimap<Word,Saved> old;
array<Word,M> tag;
int imageOf[M];
bool matches(const Saved &s, int i, Set unused) {
    if (i==m) return true;
    for (Set u=unused; u; u&=u-1) {
        int j=countr_zero(u);
        if (kind(i)!=kind(j) || tag[i]!=s.hash[j] || T[i][i]!=s.table[j][j]) continue;
        bool ok=true;
        for (int h=0; h<i; ++h) {
            int v=imageOf[h];
            if (T[h][i]!=s.table[min(v,j)][max(v,j)]) {ok=false;break;}
        }
        imageOf[i]=j;
        if (ok && matches(s,i+1,unused^bit(j))) return true;
    }
    return false;
}
Word mix(Word h) { h ^= h>>29; h *= 0x9e3779b97f4a7c15ULL; return h^(h>>30); }
bool repeatShape() {
    for (int i=0; i<m; ++i) tag[i]=mix(kind(i)+7);
    for (int t=0; t<m; ++t) {
        auto prev=tag;
        for (int i=0; i<m; ++i) {
            Word val=mix(prev[i]);
            for (int j=0; j<m; ++j) val+=A(i,j)*prev[j];
            tag[i]=mix(val);
        }
    }
    Word key=accumulate(tag.begin(),tag.begin()+m,Word(0));
    auto [a,b]=old.equal_range(key);
    for (;a!=b;++a) if (matches(a->second,0,bit(m)-1)) return true;
    old.emplace(key,Saved{T,tag});
    return false;
}
void quotient() {
    // With no attachments require a connected quotient, otherwise every
    // component must contain an attachment. Build a spanning forest.
    bool tree[M][M]={};
    Set seen=0;
    for (int i=0; i<m; ++i) if (!(seen & bit(i))) {
        if (i>=max(1,l)) return;
        Set queue=bit(i);
        seen|=queue;
        while (queue) {
            int u=countr_zero(queue); queue^=bit(u);
            for (int v=0; v<m; ++v) if (A(u,v) && !(seen&bit(v))) {
                tree[min(u,v)][max(u,v)]=true;
                queue|=bit(v); seen|=bit(v);
            }
        }
    }
    if (repeatShape()) return;
    ++shapes;
    links.clear();
    for (int i=0; i<m; ++i) for (int j=i; j<m; ++j)
        for (int t=0; t<A(i,j); ++t) links.push_back({i,j,t==0 && tree[i][j]});
    Graph g{};
    int base=m*p;
    for (int i=0; i<l; ++i) for (int j=0; j<p; ++j)
        need(insertEdge(g,base+i,i*p+j),"attachment error");
    if (p==2) {
        for (int i=l; i<l+d; ++i) need(insertEdge(g,2*i,2*i+1),"internal edge");
        auto join=[&](int a,int b){need(insertEdge(g,base+a,base+b),"fixed edge");};
        if (f==l) {
            for (int i=0; i<f; i+=2) join(i,i+1);
        } else if (f==4) {join(0,3); join(1,3); join(2,3);}
        else {need(f==6,"fixed shape"); join(0,4); join(1,4); join(4,5); join(2,5); join(3,5);}
    }
    develop(0,g);
}

int degreeLeft[M];
// Go row by row. Future vertices having the same kind and the same prefix
// of incident multiplicities can still be permuted arbitrarily.
void tables(int i, int j) {
    if (i==m) {quotient();return;}
    if (degreeLeft[i]==0) {tables(i+1,i+1);return;}
    if (j==m) return;
    int cap=min(degreeLeft[i],degreeLeft[j]);
    if (i==j) cap=(p==7 ? cap/2 : 0);
    if (p==2) {
        cap=min(cap,1);
        if (i>=l && j<l+d) cap=0;
    }
    if (j>i+1 && kind(j)==kind(j-1)) {
        bool equal=true;
        for (int k=0; k<i; ++k) if (T[k][j-1]!=T[k][j]) equal=false;
        if (equal) cap=min(cap,int(T[i][j-1]));
    }
    for (int v=0; v<=cap; ++v) {
        T[i][j]=v; degreeLeft[i]-=v; degreeLeft[j]-=v;
        tables(i,j+1);
        degreeLeft[i]+=v; degreeLeft[j]+=v; T[i][j]=0;
    }
}

int main(int argc, char **argv) try {
    need(argc==2,"supply certificate file");
    ifstream in(argv[1]);
    need(in.good(),"cannot read certificate");
    vector<array<int,4>> cases={{2,0,0,2},{7,0,0,0},{3,1,1,0},{3,4,4,0},
        {2,0,0,6},{2,0,0,10},{2,0,0,14},{2,2,2,3},{2,2,2,7},{2,2,2,11},
        {2,4,3,1},{2,4,3,5},{2,4,3,9},{2,4,4,0},{2,4,4,4},{2,6,4,3}};
    // Read all records before computing anything.
    vector<array<long long,3>> targets;
    for (auto c:cases) {
        long long y;
        for (int x:c) need((in>>y) && x==y,"wrong parameters");
        array<long long,3> data;
        for (auto &x:data) need((in>>x) && x>=0,"missing or negative count");
        need((in>>y) && y==0,"expected zero covers");
        targets.push_back(data);
    }
    string junk;
    need(!(in>>junk),"extra data");
    for (size_t z=0; z<cases.size(); ++z) {
        auto c=cases[z];
        p=c[0]; f=c[1]; l=c[2]; d=c[3]; m=(n-f)/p;
        for (int i=0; i<n; ++i) stepPoint[i]=(i>=m*p ? i : i/p*p+(i+1)%p);
        for (int i=0; i<m; ++i) degreeLeft[i]=(i<l+d ? 2 : 3);
        old.clear();
        branches=shapes=trials=passed=0;
        tables(0,0);
        cout<<p<<" "<<f<<" "<<l<<" "<<d<<" "<<shapes<<" "<<trials<<" "<<passed
            <<" 0   nodes "<<branches<<endl;
        need((array<long long,3>{shapes,trials,passed}==targets[z]),"census mismatch");
    }
    cout<<"OK, all symmetry cases replayed"<<endl;
} catch(const exception &ex) {
    cerr<<"REJECT: "<<ex.what()<<endl; return 1;
}
