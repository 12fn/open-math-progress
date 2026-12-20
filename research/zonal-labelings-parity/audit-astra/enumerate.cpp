// Connected oriented spherical cubic maps, loops and multiple edges included.
// Rooted maps by DFS, then one representative under orientation-preserving
// rerooting. No graph, planarity, coloring or isomorphism library is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Int = long long;
constexpr int MAXN=14, D=3*MAXN;
using Row = array<int,D>;
int N; // darts 3v,3v+1,3v+2 in clockwise order
Row mate, parentVertex, action;
int nextD(int d) { return d%3==2 ? d-2 : d+1; }
int prevD(int d) { return nextD(nextD(d)); }
enum { TREE, OPEN, CLOSE };

struct Counts {
    Int maps=0, rooted=0, digon=0, labelled=0, labs=0, pairs=0;
    Int bad4=0, odd=0, touches=0, crosses=0;
    Int distinctLabs=0, oneFailedDistinct=0;
} stats[4];
Int generated, weightedTrees;

// Compare the DFS word from a different root with the generating word.
// A root specifies a dart, i.e. the first slot at the first vertex.
struct ReadWord {
    unsigned vertices=0;
    unsigned long long processed=0;
    int pos=0;
    int compare(int d,int slots) {
        vertices |= 1u<<(d/3);
        for(int i=0;i<slots;i++,d=nextD(d)) {
            int e=mate[d];
            int a = (processed>>e & 1) ? CLOSE :
                    (vertices>>(e/3) & 1) ? OPEN : TREE;
            processed |= 1ULL<<d;
            int diff=a-action[pos++];
            if(diff) return diff;
            if(a==TREE) {
                diff=compare(nextD(e),2);
                if(diff) return diff;
            }
        }
        return 0;
    }
};

// Number of spanning trees via fraction-free elimination of a Laplacian minor.
Int trees() {
    Int a[MAXN][MAXN]={};
    for(int d=0;d<3*N;d++) {
        int u=d/3,v=mate[d]/3;
        a[u][u]++; a[u][v]--;
    }
    Int last=1;
    for(int k=0;k<N-2;k++) {
        assert(a[k][k]>0);
        for(int i=k+1;i<N-1;i++) for(int j=k+1;j<N-1;j++)
            a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])/last;
        last=a[k][k];
    }
    return a[N-2][N-2];
}

struct Face {
    unsigned once=0, twice=0, thrice=0;
    int length=0;
    void add(unsigned bit) {
        thrice |= twice & bit;
        twice |= once & bit;
        once |= bit;
        ++length;
    }
    // Set bits in x mean label 1; all others have label 2.
    bool ok(unsigned x,bool distinct) const {
        int s=2*popcount(once)-popcount(x&once);
        if(!distinct)
            s+=2*(length-popcount(once))-popcount(x&twice)-popcount(x&thrice);
        return s%3==0;
    }
};

int label(unsigned x,int v) { return 2-((x>>v)&1); }

// Diagnostic checks only. Neither Tait colors nor the predicted parity
// are used to generate or select assignments.
void checkProof(unsigned x, Counts &s) {
    Row c; c.fill(-1);
    Row todo{};
    int t=0;
    todo[t++]=0; c[0]=0;
    auto put=[&](int d,int color) {
        if(c[d]==-1) {c[d]=color; todo[t++]=d;}
        else assert(c[d]==color);
    };
    while(t) {
        int d=todo[--t];
        put(mate[d],c[d]);
        put(nextD(d),(c[d]+label(x,d/3))%3);
    }
    for(int d=0;d<3*N;d++)
        assert(c[d]>=0 && c[d]==c[mate[d]] && c[d]!=c[nextD(d)]);

    // Trace the two sets of components independently.
    int comp[2][MAXN];
    for(int i=0;i<2;i++) {
        fill_n(comp[i],N,-1);
        for(int r=0;r<N;r++) if(comp[i][r]<0) {
            int v=r, want=2;
            do {
                assert(comp[i][v]<0);
                comp[i][v]=r;
                int d=3*v;
                while(c[d]!=want) d=nextD(d);
                v=mate[d]/3; want=(want==2 ? i : 2);
            } while(v!=r);
            assert(want==2);
        }
    }
    bool parity[MAXN][MAXN]={};
    for(int d=0;d<3*N;d++) if(c[d]==2 && d<mate[d]) {
        int e=mate[d], u=d/3,v=e/3;
        // Boundary order on the disc obtained by thickening this edge.
        int a[]={c[nextD(d)],c[prevD(d)],c[nextD(e)],c[prevD(e)]};
        bool alternating=true;
        for(int j=0;j<4;j++) alternating &= a[j]!=a[(j+1)%4];
        assert(alternating==(label(x,u)==label(x,v)));
        if(alternating) {
            parity[comp[0][u]][comp[1][u]]^=true;
            ++s.crosses;
        } else ++s.touches;
    }
    for(auto &row:parity) for(bool b:row) assert(!b);
}

void testMap(int weight) {
    weightedTrees+=weight*trees();
    Row which; which.fill(-1);
    vector<Face> faces;
    bool digon=false;
    for(int i=0;i<3*N;i++) if(which[i]<0) {
        int d=i;
        Face f;
        do {
            assert(which[d]<0);
            which[d]=int(faces.size());
            f.add(1u<<(d/3));
            d=nextD(mate[d]);
        } while(d!=i);
        digon |= f.length==2;
        faces.push_back(f);
    }
    assert(int(faces.size())==2+N/2);
    bool loop=false,bridge=false,multiple=false;
    for(int d=0;d<3*N;d++) {
        bridge |= which[d]==which[mate[d]];
        loop |= d/3==mate[d]/3;
        multiple |= mate[d]/3==mate[nextD(d)]/3;
    }
    assert(!loop || bridge);
    if(!bridge) for(auto &f:faces) assert(!f.twice);
    Counts &s=stats[loop ? 3 : bridge ? 2 : multiple ? 1 : 0];
    ++s.maps; s.rooted+=weight; s.digon+=digon;
    sort(faces.begin(),faces.end(),[](Face a,Face b){return a.length<b.length;});
    vector<unsigned> solutions;
    for(unsigned x=0;x<(1u<<N);x++) {
        if(bridge) {
            int bad=0;
            for(auto &f:faces) if(!f.ok(x,true) && ++bad==2) break;
            s.distinctLabs+=(bad==0);
            s.oneFailedDistinct+=(bad==1);
        }
        bool good=true;
        for(auto &f:faces) if(!f.ok(x,false)) {good=false;break;}
        if(good) solutions.push_back(x);
    }
    if(!bridge) s.distinctLabs+=solutions.size(); // identical face masks
    if(!solutions.empty()) ++s.labelled;
    s.labs+=solutions.size();
    for(unsigned x:solutions) {
        if((2*popcount(x)-N)%4) {
            ++s.bad4;
            cerr<<"bad mod 4 n="<<N<<" x="<<x<<" mate:";
            for(int d=0;d<3*N;d++) cerr<<' '<<mate[d];
            cerr<<'\n';
        }
        for(unsigned y:solutions) if(x<y) {
            ++s.pairs;
            if(popcount(x^y)%2) {
                ++s.odd;
                cerr<<"odd n="<<N<<" x="<<x<<" y="<<y<<" mate:";
                for(int d=0;d<3*N;d++) cerr<<' '<<mate[d];
                cerr<<'\n';
            }
        }
    }
    for(unsigned x:solutions) checkProof(x,s);
}

void complete() {
    ++generated;
    int equal=1;
    for(int d=1;d<3*N;d++) {
        int cmp=ReadWord{}.compare(d,3);
        if(cmp<0) return;
        equal+=(cmp==0);
    }
    assert(3*N%equal==0);
    testMap(3*N/equal);
}

// Pending vertex slots are scanned depth first. After cutting along
// the tree the remaining ends must be a noncrossing matching in contour
// order. DFS requires that each close is at an ancestor of its open
// (possibly the same vertex). The two stacks are restored on return.
Row pending, opened;
void generate(int n,int p,int h,int k) {
    if(!p) {
        if(n==N && !h) {assert(k==2*N+1); complete();}
        return;
    }
    int d=pending[--p], v=d/3;
    if(n<N) {
        action[k]=TREE;
        mate[d]=3*n; mate[3*n]=d;
        parentVertex[n]=v;
        pending[p]=3*n+2; pending[p+1]=3*n+1;
        generate(n+1,p+2,h,k+1);
    }
    // A new child cannot supply closes for earlier opens. Reserve one
    // pending slot per open, including this one.
    if(p>=h+1) {
        action[k]=OPEN;
        opened[h]=d;
        generate(n,p,h+1,k+1);
    }
    if(h) {
        int e=opened[h-1], w=e/3;
        while(w>v) w=parentVertex[w];
        if(w==v) {
            action[k]=CLOSE;
            mate[d]=e; mate[e]=d;
            generate(n,p,h-1,k+1);
            opened[h-1]=e;
        }
    }
    pending[p]=d;
}

Int choose(int n,int k) {
    Int r=1;
    for(int i=1;i<=k;i++) r=r*(n-i+1)/i;
    return r;
}

int main(int argc,char **argv) {
    int limit=argc>1?atoi(argv[1]):12;
    if(limit<2 || limit>MAXN || limit%2) return 2;
    cout<<"n,class,maps,rooted,with_digon,with_solution,solutions,pairs,bad_mod4,odd_distance,touches,crossings,distinct_solutions,distinct_one_failed\n";
    const char *name[]={"simple_no_bridge","parallel_no_bridge","bridge_no_loop","loop"};
    for(N=2;N<=limit;N+=2) {
        for(auto &s:stats) s={};
        generated=weightedTrees=0;
        pending[0]=2; pending[1]=1; pending[2]=0;
        generate(1,3,0,0);
        Int total=0;
        for(int i=0;i<4;i++) {
            auto &s=stats[i];
            total+=s.rooted;
            assert(s.touches+s.crosses==s.labs*N/2);
            cout<<N<<','<<name[i]<<','<<s.maps<<','<<s.rooted<<','<<s.digon
                <<','<<s.labelled<<','<<s.labs<<','<<s.pairs<<','<<s.bad4
                <<','<<s.odd<<','<<s.touches<<','<<s.crosses<<','
                <<s.distinctLabs<<','<<s.oneFailedDistinct<<'\n';
        }
        assert(total==generated);
        int m=N/2+1;
        Int shapes=3*choose(2*N+1,N-1)/(2*N+1);
        Int catalan=choose(2*m,m)/(m+1);
        assert(weightedTrees==shapes*catalan);
        cerr<<"n="<<N<<" rooted="<<total<<" rooted_with_marked_tree="
            <<weightedTrees<<" checks passed\n";
        cout.flush();
    }
}
