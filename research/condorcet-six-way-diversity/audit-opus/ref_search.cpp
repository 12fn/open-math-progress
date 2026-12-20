// Independent referee search (audit-opus). Written from scratch; does not reuse search.cpp/check_upper.cpp.
// Relaxation: identity-normalised never-conditions on every triple; f in R_n(s) iff for every K-set S,
// #{perms of S obeying all bans on triples inside S} >= s.  Enumerates R_n(s0) for n = K..N by
// vertex extension (new label n-1 appended; triples in colex order so new triples come last),
// pruning with popcount bounds + forward checking.  Outputs |{f in R_n(s0): minscore(f) >= s}|.
// Usage: ref_search K N s0 [dump_base_file]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int K, N, S0;
int KF, NW;                       // K!, words
vector<vector<int>> kperms;       // perms of 0..K-1 : kperms[p][pos] = label  (best first)
// never-condition codes, consistent with identity: (x,p) with x in {0,1,2} local role, p in {0,1,2} position
// excluded identity-cells: (0,0),(1,1),(2,2).  Encoding to the authors' digits for comparison:
// 0:a second(0,1) 1:a third(0,2) 2:b first(1,0) 3:b third(1,2) 4:c first(2,0) 5:c second(2,1)
const int NC[6][2] = {{0,1},{0,2},{1,0},{1,2},{2,0},{2,1}};
struct BS { u64 w[12]; };
vector<array<int,3>> ktrip;       // local triples of 0..K-1 in colex order
vector<array<BS,6>> allowK;       // allowK[localtriple][d] = perms of K-set obeying ban d on that triple
inline int pc(const BS&a){int c=0;for(int i=0;i<NW;i++)c+=__builtin_popcountll(a.w[i]);return c;}
inline void andw(BS&r,const BS&a,const BS&b){for(int i=0;i<NW;i++)r.w[i]=a.w[i]&b.w[i];}
inline int pcand(const BS&a,const BS&b){int c=0;for(int i=0;i<NW;i++)c+=__builtin_popcountll(a.w[i]&b.w[i]);return c;}

vector<array<int,3>> colexTriples(int n){ vector<array<int,3>> v; for(int c=2;c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)v.push_back({a,b,c}); return v;}
int ktripIndex[16][16][16];

void initK(){
    vector<int> p(K); iota(p.begin(),p.end(),0);
    do kperms.push_back(p); while(next_permutation(p.begin(),p.end()));
    KF=kperms.size(); NW=(KF+63)/64;
    ktrip=colexTriples(K);
    for(size_t t=0;t<ktrip.size();t++) ktripIndex[ktrip[t][0]][ktrip[t][1]][ktrip[t][2]]=t;
    allowK.resize(ktrip.size());
    for(size_t t=0;t<ktrip.size();t++) for(int d=0;d<6;d++){
        BS m; memset(&m,0,sizeof m);
        int role=NC[d][0], pos=NC[d][1]; int x=ktrip[t][role];
        for(int q=0;q<KF;q++){
            // position of x among the three triple members in perm q
            int rank=0, seen=0;
            for(int i=0;i<K;i++){int l=kperms[q][i]; if(l==ktrip[t][0]||l==ktrip[t][1]||l==ktrip[t][2]){ if(l==x){rank=seen;} seen++; }}
            if(rank!=pos) m.w[q>>6]|=1ULL<<(q&63);
        }
        allowK[t][d]=m;
    }
}

// ---- level data ----
struct Level { int n; vector<array<int,3>> trip; map<array<int,3>,int> tidx; vector<uint8_t> asg; vector<uint8_t> score; size_t cnt=0; };

// generic extension search state (per thread)
struct Ext {
    int n;                                   // new size; new label = n-1
    vector<array<int,3>> trip;               // colex triples of [n]
    map<array<int,3>,int> tidx;
    vector<vector<int>> ksets;               // K-sets containing n-1 (sorted)
    vector<int> newT;                        // indices (in trip) of new triples (contain n-1)
    // for each new triple: list of (kset index, local triple index)
    vector<vector<pair<int,int>>> occ;
    // for each kset: old triples (global idx, local idx)
    vector<vector<pair<int,int>>> oldIn;
    int s0;
    // search buffers
    vector<BS> mask; vector<int> dig; vector<uint8_t> out; vector<uint8_t> outScore; size_t sols=0;
    void setup(int n_, int s){
        n=n_; s0=s; trip=colexTriples(n); for(size_t i=0;i<trip.size();i++) tidx[trip[i]]=i;
        // ksets containing n-1
        vector<int> idx(n-1); iota(idx.begin(),idx.end(),0);
        int m=n-1; // choose K-1 from m
        vector<int> sel(m,0); fill(sel.begin(),sel.begin()+K-1,1);
        do{ vector<int> S; for(int i=0;i<m;i++) if(sel[i]) S.push_back(i); S.push_back(n-1); ksets.push_back(S);} while(prev_permutation(sel.begin(),sel.end()));
        for(size_t i=0;i<trip.size();i++) if(trip[i][2]==n-1) newT.push_back(i);
        occ.assign(newT.size(),{}); oldIn.assign(ksets.size(),{});
        for(size_t k=0;k<ksets.size();k++){
            auto &S=ksets[k]; int loc[16]; for(int i=0;i<16;i++)loc[i]=-1; for(int i=0;i<K;i++)loc[S[i]]=i;
            for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)for(int c=b+1;c<K;c++){
                array<int,3> g={S[a],S[b],S[c]}; int gi=tidx[g]; int li=ktripIndex[a][b][c];
                if(g[2]==n-1){ int j=find(newT.begin(),newT.end(),gi)-newT.begin(); occ[j].push_back({(int)k,li}); }
                else oldIn[k].push_back({gi,li});
            }
        }
    }
    vector<uint8_t> full; // current full assignment (length trip.size())
    vector<char> assigned;
    void dfs(int depth){
        int nt=newT.size();
        if(depth==nt){
            int mn=255; for(auto &m:mask) mn=min(mn,pc(m));
            out.insert(out.end(),full.begin(),full.end()); outScore.push_back(mn); sols++; return;
        }
        // forward checking: choose unassigned new triple with fewest viable digits
        // tie-break among equal viable counts: smallest total child size (sum over viable digits of min
        // over affected K-sets of popcount) -- a heuristic only; it never removes a branch.
        int best=-1,bestc=7; long bestw=LONG_MAX; int bestv[6]; int bv=0;
        for(int j=0;j<nt;j++) if(!assigned[j]){
            int v[6],c=0; long w=0;
            for(int d=0;d<6;d++){
                bool ok=true; int mn=100000;
                for(auto &o:occ[j]){ int q=pcand(mask[o.first],allowK[o.second][d]); if(q<s0){ok=false;break;} mn=min(mn,q);}
                if(ok){ v[c++]=d; w+=mn; }
            }
            if(c==0) return;
            if(c<bestc||(c==bestc&&w<bestw)){bestc=c;bestw=w;best=j;memcpy(bestv,v,sizeof v);bv=c;}
        }
        assigned[best]=1;
        vector<BS> saved(occ[best].size());
        for(size_t i=0;i<occ[best].size();i++) saved[i]=mask[occ[best][i].first];
        for(int i=0;i<bv;i++){
            int d=bestv[i];
            for(auto &o:occ[best]) andw(mask[o.first],mask[o.first],allowK[o.second][d]);
            full[newT[best]]=d;
            dfs(depth+1);
            for(size_t q=0;q<occ[best].size();q++) mask[occ[best][q].first]=saved[q];
        }
        assigned[best]=0;
    }
    void run(const uint8_t* base){ // base: assignment on triples of [n-1] (colex prefix)
        int ot=trip.size()-newT.size();
        full.assign(trip.size(),255); memcpy(full.data(),base,ot);
        mask.resize(ksets.size());
        for(size_t k=0;k<ksets.size();k++){
            BS m; memset(&m,0,sizeof m); for(int q=0;q<KF;q++) m.w[q>>6]|=1ULL<<(q&63);
            for(auto &o:oldIn[k]) andw(m,m,allowK[o.second][base[o.first]]);
            mask[k]=m;
            if(pc(m)<s0) return;
        }
        assigned.assign(newT.size(),0);
        dfs(0);
    }
};

int main(int argc,char**argv){
    K=atoi(argv[1]); N=atoi(argv[2]); S0=atoi(argv[3]);
    int threads = argc>4? atoi(argv[4]):4;
    const char* dump = argc>5? argv[5]:nullptr;
    initK();
    // base level: n=K as extension from n=K-1 with zero K-sets? Simpler: treat K-set [K] as the only K-set
    // and do the same forward-checking DFS over all C(K,3) triples.
    vector<uint8_t> cur, curScore; int ntrip=ktrip.size();
    {
        Ext e; e.n=K; e.s0=S0; e.trip=ktrip; e.ksets={{}}; for(int i=0;i<K;i++)e.ksets[0].push_back(i);
        for(int t=0;t<ntrip;t++){ e.newT.push_back(t); e.occ.push_back({{0,t}}); }
        e.oldIn.assign(1,{});
        e.full.assign(ntrip,255); e.mask.resize(1); BS m; memset(&m,0,sizeof m); for(int q=0;q<KF;q++) m.w[q>>6]|=1ULL<<(q&63); e.mask[0]=m;
        e.assigned.assign(ntrip,0); e.dfs(0);
        cur=e.out; curScore=e.outScore;
    }
    auto report=[&](int n,const vector<uint8_t>&sc){
        map<int,size_t> h; for(auto x:sc) h[x]++;
        size_t cum=0; vector<pair<int,size_t>> rows;
        for(auto it=h.rbegin();it!=h.rend();++it){cum+=it->second; rows.push_back({it->first,cum});}
        int maxs=h.empty()?-1:h.rbegin()->first;
        printf("n=%d |R_n(%d)|=%zu max_minscore=%d cumulative:",n,S0,sc.size(),maxs);
        for(auto &r:rows) printf(" s>=%d:%zu",r.first,r.second); printf("\n"); fflush(stdout);
    };
    report(K,curScore);
    if(dump){ // dump base table in authors' format: digits string + score, sorted
        vector<string> lines; for(size_t i=0;i<curScore.size();i++){ string w; for(int t=0;t<ntrip;t++) w+=char('0'+cur[i*ntrip+t]); w+=" "+to_string(curScore[i]); lines.push_back(w);} sort(lines.begin(),lines.end());
        FILE*f=fopen(dump,"w"); for(auto&l:lines) fprintf(f,"%s\n",l.c_str()); fclose(f);
    }
    for(int n=K+1;n<=N;n++){
        int ot=n-1; int oldT=(ot*(ot-1)*(ot-2))/6; size_t nb=curScore.size();
        vector<Ext> ex(threads); for(auto&e:ex) e.setup(n,S0);
        atomic<size_t> next(0);
        vector<thread> th;
        for(int t=0;t<threads;t++) th.emplace_back([&,t]{ size_t i; while((i=next++)<nb){ size_t before=ex[t].outScore.size(); ex[t].run(&cur[i*oldT]); for(size_t q=before;q<ex[t].outScore.size();q++) ex[t].outScore[q]=min<int>(ex[t].outScore[q],curScore[i]); } });
        for(auto&x:th)x.join();
        vector<uint8_t> nxt,ns; for(auto&e:ex){ nxt.insert(nxt.end(),e.out.begin(),e.out.end()); ns.insert(ns.end(),e.outScore.begin(),e.outScore.end()); }
        cur.swap(nxt); curScore.swap(ns);
        report(n,curScore);
        if(getenv("DUMP_TOP") && n==N){ // write up to 50 assignments of maximal min-score at final level
            int mx=0; for(auto x:curScore) mx=max<int>(mx,x); int nt=n*(n-1)*(n-2)/6; FILE*f=fopen(getenv("DUMP_TOP"),"w"); int c=0;
            for(size_t i=0;i<curScore.size()&&c<50;i++) if(curScore[i]==mx){ for(int t=0;t<nt;t++) fputc('0'+cur[i*nt+t],f); fprintf(f," %d\n",mx); c++; }
            fclose(f);
        }
        if(curScore.empty()) break;
    }
}
