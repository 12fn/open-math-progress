// Heuristic discovery only. The proof needs none of these computations.
// Build and run from the project root with discovery/replay.sh.
#include <bits/stdc++.h>
using namespace std;
using Z = long long;
using Mask = unsigned;
constexpr Mask M = 1u << 16, ALL = M-1;

struct Vec {
    Z x,y,z;
    Vec operator-(Vec a) const { return {x-a.x,y-a.y,z-a.z}; }
    Vec operator+(Vec a) const { return {x+a.x,y+a.y,z+a.z}; }
    Z dot(Vec a) const { return x*a.x+y*a.y+z*a.z; }
    Vec cross(Vec a) const { return {y*a.z-z*a.y,z*a.x-x*a.z,x*a.y-y*a.x}; }
};
using Points = array<Vec,16>;
mt19937 rng;
int noise(int w) { return int(rng()%(2*w+1))-w; }
Vec step(int w) { return {noise(w),noise(w),noise(w)}; }
int countBits(Mask m) { return __builtin_popcount(m); }

struct Plane { Vec n; Mask outside,ties; };
vector<Plane> planes;

void generate(const Points &p, bool anchored) {
    planes.clear();
    for (int i=0;i<16;i++) for (int j=0;j<i;j++) for (int k=0;k<j;k++) {
        Vec n=(p[j]-p[i]).cross(p[k]-p[i]);
        Mask out=0, tie=0;
        for (int l=0;l<16;l++) {
            Z d=n.dot(p[l]-p[i]);
            if (d>0) out |= 1u<<l;
            if (d==0) tie |= 1u<<l;
        }
        if (countBits(tie)!=3) continue;
        auto add = [&](Vec v, Mask e) {
            if (!anchored || (countBits(e)<=4 && v.dot(p[i])>0))
                planes.push_back({v,e,tie});
        };
        add(n,out);
        add(Vec{0,0,0}-n,ALL^out^tie);
    }
}

bool spans(int a, int b, int c, int d) {
    Vec A=planes[a].n, B=planes[b].n, C=planes[c].n, D=planes[d].n;
    auto det=[](Vec x,Vec y,Vec z){Vec t=y.cross(z); return __int128(x.x)*t.x+__int128(x.y)*t.y+__int128(x.z)*t.z;};
    auto s=det(A,B,C);
    auto same=[&](__int128 t){return t && ((t>0)==(s>0));};
    return s && same(det(B,A,D)) && same(det(A,C,D)) && same(det(C,B,D));
}

// Boundedness screen for the annealer. A one-cut option is the largest
// permitted exclusion set at that oriented triangle. Branch on an uncovered
// bit and keep four-cut solutions only if the normals positively span.
// Covers with fewer than four cuts pass this preliminary screen.
struct Option { int id; Mask bits; };
int freq[16], chosen[4];
bool cover(Mask m,int depth,const vector<Option>& opts) {
    if (m==0) return true;
    int rare=INT_MAX;
    Mask bit=0;
    for (Mask r=m;r;r&=r-1) {
        int f=freq[__builtin_ctz(r)];
        if (f<rare) rare=f,bit=r&-r;
    }
    if (depth==3) {
        for (auto o:opts)
            if (!(m&~o.bits) && spans(chosen[0],chosen[1],chosen[2],o.id)) return true;
        return false;
    }
    vector<Option> rest;
    for (auto o:opts) if (m & ~bit & o.bits) rest.push_back(o);
    for (auto o:opts) if (o.bits&bit) {
        chosen[depth]=o.id;
        if (cover(m&~o.bits,depth+1,rest)) return true;
    }
    return false;
}
bool bounded(Mask m) {
    vector<Option> opts;
    fill(freq,freq+16,0);
    for (int i=0;i<(int)planes.size();i++) {
        auto &c=planes[i];
        if (c.outside&~m) continue;
        Mask bits=c.outside|(c.ties&m);
        if (!bits) continue;
        for (Mask r=bits;r;r&=r-1) freq[__builtin_ctz(r)]++;
        opts.push_back({i,bits});
    }
    sort(opts.begin(),opts.end(),[](Option a,Option b) {
        return countBits(a.bits)>countBits(b.bits);
    });
    return cover(m,0,opts);
}

vector<Mask> trouble;

// Stage 1. Score the point configuration using a relaxation. Each plane
// gives eight one-cut exclusion masks. Zeta transform, fourth power,
// inversion count unions of four masks modulo 2^32. Only a heuristic.
int score(const Points &p, int limit) {
    generate(p,false);
    static uint32_t a[M];
    fill(a,a+M,0);
    for (auto &c:planes) {
        for (Mask r=c.ties;;r=(r-1)&c.ties) {
            a[r|c.outside]=1;
            if (!r) break;
        }
    }
    for (Mask j=1;j<M;j*=2)
        for (Mask i=0;i<M;i+=2*j)
            for (Mask k=i;k<i+j;k++) a[k+j]+=a[k];
    for (auto &x:a) { x*=x; x*=x; }
    for (Mask j=1;j<M;j*=2)
        for (Mask i=0;i<M;i+=2*j)
            for (Mask k=i;k<i+j;k++) a[k+j]-=a[k];
    int f=count(a,a+M,0u);
    if (f>limit) return f;
    for (Mask m:trouble)
        if (a[m] && !bounded(m) && ++f>limit) return f;
    if (!f) for (Mask m=1;m<M;m++) if (!bounded(m)) {
        trouble.push_back(m);
        if (++f>limit) break;
    }
    return f;
}

Points start() {
    rng.seed(2);
    Points p;
    int k=0;
    for (int i:{-1,1}) for (int j:{-1,1}) {
        p[k++]={0,100*i,162*j};
        p[k++]={100*i,162*j,0};
        p[k++]={162*j,0,100*i};
    }
    p[12]={-104,-104,-104};
    p[13]={104,-104,104};
    p[14]={104,104,-104};
    p[15]={-104,104,104};
    for (auto &v:p) v=v+step(4);
    int current=100000;
    for (int it=0;it<10000;it++) {
        Points q=p;
        if (it) {
            int i=(rng()%3)?rng()%16:12+rng()%4;
            int w=1+rng()%30;
            q[i]=q[i]+step(w);
        }
        double temp=6*(1-(it%2500)/2500.0);
        int limit=current-int(temp*log((1.+rng())/(2.+rng.max())));
        int next=score(q,limit);
        if (!next) {
            cerr<<"First stage passed at iteration "<<it<<"\n";
            auto shrink=[](Z x) { return Z(nearbyint(nearbyint(x/13.)/2.)); };
            for (auto &v:q) v={shrink(v.x),shrink(v.y),shrink(v.z)};
            return q;
        }
        if (next<=limit) p=q,current=next;
    }
    throw runtime_error("no starting configuration");
}

// Stage 2. Reward a depth-four tree whose leaves are twelve-free-bit templates.
struct Pair { int i,j; Mask out; };
vector<Pair> byTies[M];
vector<Mask> nonempty;
int ternary[M], seen[43046721], epoch;
vector<Mask> layer[5];

int reward(const Points &p) {
    generate(p,true);
    ++epoch;
    for (auto &l:layer) l.clear();
    for (Mask i:nonempty) byTies[i].clear();
    nonempty.clear();
    // Match pairs of triangles by their six free bits.
    for (int i=0;i<(int)planes.size();i++) for (int j=0;j<i;j++) {
        auto &c=planes[i], &d=planes[j];
        Mask t=c.ties|d.ties, b=c.outside|d.outside;
        if ((c.ties&d.ties)||(t&b)||countBits(b)>4) continue;
        if (byTies[t].empty()) nonempty.push_back(t);
        byTies[t].push_back({i,j,b});
    }
    for (Mask i:nonempty) for (Mask j:nonempty) {
        if ((i&j) || i>=j) continue;
        Mask fixed=ALL^i^j;
        for (auto &u:byTies[i]) if (!(u.out&j))
            for (auto &v:byTies[j]) if (!(v.out&i)) {
                Mask m=u.out|v.out;
                int key=ternary[fixed]+ternary[m];
                if (seen[key]==epoch || !spans(u.i,u.j,v.i,v.j)) continue;
                layer[4].push_back((fixed<<16)|m);
                seen[key]=epoch;
            }
    }
    // The base-three key has digits 0 free, 1 inside, 2 outside.
    // Merge two patterns agreeing everywhere but a single fixed bit.
    for (int j=4;j>0;j--) for (Mask v:layer[j]) {
        Mask fixed=v>>16,m=v&ALL;
        int k=ternary[fixed]+ternary[m];
        for (Mask r=m;r;r&=r-1) {
            Mask bit=r&-r;
            int t=ternary[bit];
            if (seen[k-t]==epoch && seen[k-2*t]!=epoch) {
                seen[k-2*t]=epoch;
                layer[j-1].push_back(v-65537u*bit);
            }
        }
    }
    return layer[3].size()+80*layer[2].size()+4000*layer[1].size();
}

Points improve(Points p) {
    for (int i=1,t=1;i<int(M);i*=2,t*=3)
        for (int j=0;j<i;j++) ternary[i+j]=t+ternary[j];
    rng.seed(2);
    int current=-1;
    for (int it=0;it<2500;it++) {
        int i=rng()%16;
        Vec prev=p[i];
        if (it) {
            Vec a;
            do { a=prev+step(1); } while (max({abs(a.x),abs(a.y),abs(a.z)})>16);
            p[i]=a;
        }
        int v=reward(p);
        if (!layer[0].empty()) {
            cerr<<"Complete tree at iteration "<<it<<"\n";
            return p;
        }
        if (v>=current || v>current+70.*log((rng()+1.)/(rng.max()+2.))) current=v;
        else p[i]=prev;
    }
    throw runtime_error("no tree");
}

// Stage 3. Emit one quadruple for each realized four-bit pattern.
set<Mask> emitted;
array<int,4> ids;
void emit(int depth, int first, Mask out, Mask ties) {
    if (depth==4) {
        Mask key=(out<<16)|ties;
        if (!emitted.count(key) && spans(ids[0],ids[1],ids[2],ids[3])) {
            emitted.insert(key);
            cout<<out<<" "<<(ALL^ties^out);
            for (int i:ids) cout<<" "<<planes[i].ties;
            cout<<"\n";
        }
        return;
    }
    for (int j=first;j<(int)planes.size();j++) {
        auto &c=planes[j];
        if (ties&c.ties || (out|c.outside)&(ties|c.ties)) continue;
        ids[depth]=j;
        emit(depth+1,j+1,out|c.outside,ties|c.ties);
    }
}
int main() {
    auto p=improve(start());
    for (Vec x:p) cout<<x.x<<" "<<x.y<<" "<<x.z<<"\n";
    emit(0,0,0,0);
}
