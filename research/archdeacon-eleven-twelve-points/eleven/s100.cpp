#include <algorithm>
#include <iomanip>
#include <bit>
#include <chrono>
#include <cstdint>
#include <sstream>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <set>
#include <vector>
#include <omp.h>
using namespace std;
using Clock=chrono::steady_clock;
double seconds(Clock::time_point t){return chrono::duration<double>(Clock::now()-t).count();}
using U=uint64_t;
using B=uint8_t;
constexpr int N=11;
constexpr int cutoff[]={0,0,0,0,0,1,4,10,21,38,64,100};
void check(bool ok,const char* what){if(!ok)throw runtime_error(what);}
struct Sys {
    B r[N][N-1]{};
    int cmp(const Sys& b)const{return memcmp(r,b.r,sizeof r);}
    bool operator<(const Sys& b)const{return cmp(b)<0;}
    bool operator==(const Sys& b)const{return cmp(b)==0;}
};
string show(const Sys& x,int n){
    string s;
    for(int i=0;i<n;i++){
        if(i)s+=' ';
        for(int j=0;j<n-1;j++)s+="0123456789A"[x.r[i][j]];
    }
    return s;
}
struct Score{int bad=0,del[N]{};};
Score score(const Sys& x,int n){
    int p[N][N]; Score s;
    for(int i=0;i<n;i++)for(int j=0;j<n-1;j++)p[i][x.r[i][j]]=j;
    auto sign=[&](int i,int a,int b,int c){
        return (p[i][a]<p[i][b])^(p[i][b]<p[i][c])^(p[i][c]<p[i][a]);
    };
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
        int t=sign(a,b,c,d);
        if(t!=sign(b,a,c,d) && t==sign(c,a,b,d) && t!=sign(d,a,b,c))continue;
        s.bad++; s.del[a]++; s.del[b]++; s.del[c]++; s.del[d]++;
    }
    for(int i=0;i<n;i++)s.del[i]=s.bad-s.del[i];
    return s;
}
// From a proposed label 0, its first neighbor and the sense, the map is forced.
// A deleted label, if present, is carried to position k.
struct Frame{B old[N],label[N]; int step;};
void row(B* dst,const Sys& x,int n,const Frame& f,int i,int skip){
    const B* src=x.r[f.old[i]];
    int j=0;
    while(f.label[src[j]]!=(i==0))j++;
    for(int h=0;h<n-1;h++){
        int v=f.label[src[j]];
        if(v!=skip)*dst++=v;
        j+=f.step;
        if(j<0)j+=n-1;
        if(j>=n-1)j=0;
    }
}
Sys canon(const Sys& x,int n,int drop=-1, vector<Frame>* ties=nullptr){
    int k=n-(drop>=0);
    Sys best{}; best.r[1][0]=255;
    for(int i=0;i<k-1;i++)best.r[0][i]=i+1;
    Frame f{};
    if(drop>=0){f.old[k]=drop; f.label[drop]=k;}
    for(int a=0;a<n;a++)if(a!=drop)for(int b=0;b<n-1;b++)if(x.r[a][b]!=drop)
    for(int step:{1,-1}){
        f.old[0]=a; f.label[a]=0; f.step=step;
        for(int t=1,j=b;t<k;){
            int v=x.r[a][j]; if(v!=drop){f.old[t]=v; f.label[v]=t++;}
            j+=step; if(j<0)j+=n-1; if(j>=n-1)j=0;
        }
        int cmp=0;
        for(int i=1;i<k;i++){
            B tmp[N]; row(tmp,x,n,f,i,k);
            if(!cmp)cmp=memcmp(tmp,best.r[i],k-1);
            if(cmp>0)break;
            if(cmp<0)memcpy(best.r[i],tmp,k-1);
        }
        if(ties && cmp<=0){if(cmp<0)ties->clear(); ties->push_back(f);}
    }
    return best;
}
struct Side{
    B gap[N]{},tip[N]{};
    B bad=0,del[N]{};
    bool operator<(const Side& b)const{return memcmp(this,&b,sizeof(Side))<0;}
    bool operator==(const Side& b)const{return memcmp(this,&b,sizeof(Side))==0;}
};
static_assert(sizeof(Side)==3*N+1);
struct Flag{Sys core; Side side;
    bool operator<(const Flag& o)const{
        int c=core.cmp(o.core);return c<0 || (c==0 && side<o.side);
    }
    bool operator==(const Flag&)const=default;
};
void flags(const Sys& x,int n,vector<Flag>& out){
    Score s=score(x,n);
    vector<Frame> ties; int k=n-1;
    for(int d=0;d<n;d++){
        Sys core=canon(x,n,d,&ties);
        for(auto& f:ties){
            Side u; u.bad=s.bad;
            row(u.tip,x,n,f,k,-1);
            for(int i=0;i<k;i++){
                u.del[i]=s.del[f.old[i]];
                B tmp[N]; row(tmp,x,n,f,i,-1);
                int j=1;while(tmp[j]!=k)j++;
                u.gap[i]=j-1; // after this index in the core row
            }
            out.push_back({core,u});
        }
    }
}
struct Edges{
    U touch[N]{},low[N]{},hi[N]{},all=0;
    int count=0;
    Edges(int k){
        for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
            U bit=1ULL<<count++;
            touch[i]|=bit;touch[j]|=bit;low[i]|=bit;hi[j]|=bit;all|=bit;
        }
    }
};
struct Wing{
    Side s;
    U pos[N]{}; // comparison masks at this tip for each insertion of the other tip
    Wing(const Side& t,int k):s(t){
        int p[N];
        for(int i=0;i<k;i++)p[s.tip[i]]=i;
        for(int g=0;g<k;g++){
            int h=0;
            for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,h++)
                if((p[i]+k-1-g)%k<(p[j]+k-1-g)%k)pos[g]|=1ULL<<h;
        }
    }
};
struct Group{
    int k; Sys core; Score sc; Edges e;
    U pref[N][N]{}; // incident pairs whose other endpoint is in positions 0..g
    vector<Wing> w;
    Group(int k,const Flag* first,const Flag* end):k(k),core(first->core),sc(score(core,k)),e(k){
        for(int i=0;i<k;i++){
            U m=0;
            for(int g=0;g<k-1;g++){
                m|=e.touch[i]&e.touch[core.r[i][g]];
                pref[i][g]=m;
            }
        }
        w.reserve(end-first);
        for(;first!=end;first++)w.emplace_back(first->side,k);
    }
    Sys assemble(const Side& a,const Side& b,int flips,int g,int h)const{
        if(k<3 || k>N-2 || g<0 || g>=k || h<0 || h>=k)throw runtime_error("bad dimensions");
        Sys x;
        for(int i=0;i<k;i++){
            int t=0;
            for(int j=0;j<k-1;j++){
                x.r[i][t++]=core.r[i][j];
                if(b.gap[i]==j && (flips>>i&1))x.r[i][t++]=k+1;
                if(a.gap[i]==j)x.r[i][t++]=k;
                if(b.gap[i]==j && !(flips>>i&1))x.r[i][t++]=k+1;
            }
        }
        for(int j=0;j<k;j++){
            x.r[k][j+(j>g)]=a.tip[j];
            x.r[k+1][j+(j>h)]=b.tip[j];
        }
        x.r[k][g+1]=k+1;
        x.r[k+1][h+1]=k;
        return x;
    }
};
struct Stats{
    U pairs=0,patterns=0,grids=0,hits=0;
    void add(const Stats& b){pairs+=b.pairs;patterns+=b.patterns;grids+=b.grids;hits+=b.hits;}
};
struct Output{Stats st;vector<Sys> found;};
// Each call fixes the common system and the first side in sorted order.
void run_first(const Group& c,int first,int bound,Output& out){
    const int k=c.k; const auto& e=c.e;
    const Wing& x=c.w[first]; const Side& a=x.s;
    for(size_t second=first;second<c.w.size();second++){
        const Wing& y=c.w[second]; const Side& b=y.s;
        out.st.pairs++;
        int base=int(a.bad)+b.bad-c.sc.bad, budget=bound-base;
        if(budget<0)continue;
        int lower=max(a.bad,b.bad),need[N],maxneed=0,sum=0;
        for(int i=0;i<k;i++){
            need[i]=lower-a.del[i]-b.del[i]+c.sc.del[i];
            maxneed=max(maxneed,need[i]); sum+=max(0,need[i]);
        }
        if(maxneed>budget || sum>(k-2)*budget)continue;
        U lo=0,hi=0; int ties=0;
        for(int i=0;i<k;i++){
            int u=a.gap[i],v=b.gap[i];
            if(u==v)ties|=1<<i;
            U positive=c.pref[i][u]^c.pref[i][v];
            if(u<=v)positive^=e.touch[i];
            lo|=positive&e.low[i];hi|=positive&e.hi[i];
        }
        int mask=0;
        for(;;){
            out.st.patterns++;
            U both=lo^hi;
            if(popcount(both)>=e.count-budget){
                out.st.grids++;
                for(int g=0;g<k;g++){
                    U ok=both&~(lo^x.pos[g]);
                    if(popcount(ok)<e.count-budget)continue;
                    for(int h=0;h<k;h++){
                        U bad=e.all^(ok&(lo^y.pos[h]));
                        int cost=popcount(bad);
                        if(cost>budget)continue;
                        int i=0;
                        for(;i<k;i++)if(cost-popcount(bad&e.touch[i])<need[i])break;
                        if(i<k)continue;
                        Sys t=c.assemble(a,b,mask,g,h);
                        Score s=score(t,k+2);
                        check(s.bad==base+cost && s.del[k]==b.bad && s.del[k+1]==a.bad,"bad gluing");
                        for(i=0;i<k;i++)check(s.del[i]==lower-need[i]+cost-popcount(bad&e.touch[i]),"bad deletion");
                        out.st.hits++;
                        out.found.push_back(canon(t,k+2));
                    }
                }
            }
            if(mask==ties)break;
            int next=(mask-ties)&ties;
            for(int d=mask^next;d;d&=d-1){
                int i=countr_zero(unsigned(d));lo^=e.low[i];hi^=e.hi[i];
            }
            mask=next;
        }
    }
}
template<typename T> void dedup(vector<T>& v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
void describe(int n,int bound,const vector<Sys>& systems){
    map<int,U> hist;
    for(auto& t:systems){int b=score(t,n).bad; check(b<=bound,"over bound"); hist[b]++;}
    cout<<"n="<<n<<" bound="<<bound<<" total="<<systems.size()<<" histogram";
    for(auto [b,f]:hist)cout<<" "<<b<<"="<<f;
    cout<<endl;
}
vector<Sys> seed(int bound){
    vector<Sys> v;
    for(int m=0;m<16;m++){
        Sys x;
        for(int i=0;i<4;i++){
            for(int j=0,t=0;j<4;j++)if(i!=j)x.r[i][t++]=j;
            if(m>>i&1)swap(x.r[i][1],x.r[i][2]);
        }
        if(score(x,4).bad<=bound)v.push_back(canon(x,4));
    }
    dedup(v);return v;
}
vector<Flag> make_flags(int n,const vector<Sys>& v){
    vector<Flag> f; f.reserve(n*v.size()*2);
    for(auto& x:v)flags(x,n,f);
    dedup(f);return f;
}
vector<size_t> boundaries(const vector<Flag>& f){
    vector<size_t> idx;
    for(size_t i=0;i<f.size();i++)if(!i||!(f[i-1].core==f[i].core))idx.push_back(i);
    idx.push_back(f.size());
    U pairs=0,largest=0;
    for(size_t i=1;i<idx.size();i++){
        U m=idx[i]-idx[i-1];
        pairs+=m*(m+1)/2; largest=max(largest,m);
    }
    cout<<"groups="<<idx.size()-1<<" sides="<<f.size()<<" largest="<<largest<<" pairs="<<pairs<<endl;
    return idx;
}
vector<Sys> step(int n,int bound,const vector<Sys>& v){
    auto t=Clock::now();
    vector<Flag> f=make_flags(n-1,v); auto idx=boundaries(f);
    cout<<"prep_s="<<seconds(t)<<endl;
    vector<Sys> all; Stats total;
    #pragma omp parallel for schedule(dynamic)
    for(size_t i=0;i<idx.size()-1;i++){
        Group c(n-2,&f[idx[i]],f.data()+idx[i+1]);
        Output o;
        for(int j=0;j<int(c.w.size());j++)run_first(c,j,bound,o);
        dedup(o.found);
        #pragma omp critical
        {
            total.add(o.st);
            all.insert(all.end(),o.found.begin(),o.found.end());
        }
    }
    cout<<"patterns="<<total.patterns<<" grids="<<total.grids<<" hits="<<total.hits<<" before_merge="<<all.size()<<endl;
    dedup(all);
    cout<<"step_s="<<seconds(t)<<endl;
    return all;
}
void save(string prefix,int n,const vector<Sys>& v){
    ofstream file(prefix+to_string(n)+".txt");
    for(auto& x:v)file<<show(x,n)<<'\n';
    file.close();check(bool(file),"write failed");
}
vector<Sys> read_systems(const string& path,int n){
    ifstream input(path);
    vector<Sys> v;
    string line;
    while(getline(input,line)){
        istringstream in(line);
        Sys x;
        for(int i=0;i<n;i++){
            string r;
            in>>r;
            check(int(r.size())==n-1,"wrong row length");
            unsigned seen=1U<<i;
            for(int j=0;j<n-1;j++){
                int z=r[j]=='A'?10:r[j]-'0';
                check(z>=0 && z<n && !(seen>>z&1),"invalid row");
                x.r[i][j]=z;
                seen|=1U<<z;
            }
        }
        string extra;
        check(!(in>>extra),"extra characters");
        check(x==canon(x,n) && (v.empty() || v.back()<x),"input not canonical or sorted");
        check(score(x,n).bad<=cutoff[n],"input exceeds bound");
        v.push_back(x);
    }
    check(input.eof() && !input.bad() && v.size(),"error reading input");
    return v;
}

// The metadata describes all groups. Only IDs explicitly requested are searched.
// Group order, then side order within a group, give a single global side index.
constexpr int cases=256;
void batch(int n,const string& path,const vector<int>& ids){
    check(n==10 || n==11,"bad batch size");
    auto start=Clock::now();
    auto v=read_systems(path,n-1);
    auto f=make_flags(n-1,v);
    auto idx=boundaries(f);
    vector<Group> groups;
    groups.reserve(idx.size()-1);
    vector<pair<int,int>> jobs[cases];
    cout<<"sizes";
    for(size_t i=0;i+1<idx.size();i++){
        groups.emplace_back(n-2,&f[idx[i]],f.data()+idx[i+1]);
        cout<<' '<<idx[i+1]-idx[i];
        for(size_t j=idx[i];j<idx[i+1];j++)
            jobs[j%cases].emplace_back(i,j-idx[i]);
    }
    cout<<endl<<"ready "<<v.size()<<' '<<cases<<' '<<setprecision(10)<<seconds(start)<<endl;
    for(int id:ids){
        start=Clock::now();
        Output o;
        for(auto [i,j]:jobs[id])run_first(groups[i],j,cutoff[n],o);
        dedup(o.found);
        double elapsed=seconds(start);
        cout<<"done "<<id<<' '<<jobs[id].size()<<' '<<o.st.pairs<<' '<<o.st.patterns<<' '
            <<o.st.grids<<' '<<o.st.hits<<' '<<o.found.size()<<' '<<elapsed<<'\n';
        for(auto& x:o.found)cout<<show(x,n)<<'\n';
        cout<<flush;
        check(bool(cout),"output pipe failed");
    }
}
int main(int argc,char** argv){
    try{
        check(argc>=4,"usage: search tables|all MAX PREFIX, batch N INPUT [IDs...], plant 10 INPUT PREFIX");
        string mode=argv[1]; int last=stoi(argv[2]);
        if(mode=="batch"){
            vector<int> ids;
            set<int> seen;
            for(int i=4;i<argc;i++){
                int id=stoi(argv[i]);
                check(0<=id && id<cases && seen.insert(id).second,"invalid or duplicate ID");
                ids.push_back(id);
            }
            batch(last,argv[3],ids);
        }else if(mode=="plant"){
            check(last==10 && argc==5,"plant expects 10 INPUT PREFIX");
            auto v=read_systems(argv[3],9);
            auto t=step(10,64,v);
            describe(10,64,t);
            save(argv[4],10,t);
        }else{
            bool full=mode=="all";
            check(argc==4 && (full||mode=="tables") && last>=4 && last<=(full?6:11),"bad mode or size");
            vector<Sys> v;
            for(int n=4;n<=last;n++){
                int b=full?n*(n-1)*(n-2)*(n-3)/24:cutoff[n];
                v=n==4?seed(b):step(n,b,v);
                describe(n,b,v);save(argv[3],n,v);
            }
        }
    }catch(const exception& e){
        cerr<<"ERROR: "<<e.what()<<endl;
        return 1;
    }
}
