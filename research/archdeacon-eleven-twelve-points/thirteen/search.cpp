#include <algorithm>
#include <array>
#include <filesystem>
#include <numeric>
#include <random>
#include <atomic>
#include <fcntl.h>
#include <unistd.h>
#include <zstd.h>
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
constexpr int N=13;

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
        for(int j=0;j<n-1;j++)s+="0123456789ABC"[x.r[i][j]];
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
void positions(const Sys& x,int n,int (&p)[N][N]){
    for(int i=0;i<n;i++)for(int j=0;j<n-1;j++)p[i][x.r[i][j]]=j;
}
bool bad_four(const int (&p)[N][N],int a,int b,int c,int d){
    auto sign=[&](int v,int i,int j,int k){
        return (p[v][i]<p[v][j])^(p[v][j]<p[v][k])^(p[v][k]<p[v][i]);
    };
    int s=sign(a,b,c,d);
    return s==sign(b,a,c,d) || s!=sign(c,a,b,d) || s==sign(d,a,b,c);
}

bool odd_fives(const Sys& x,int n){
    int p[N][N];
    positions(x,n,p);
    B bad[1U<<N];
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)
        bad[(1<<a)|(1<<b)|(1<<c)|(1<<d)]=bad_four(p,a,b,c,d);
    // The XOR of the five-set scores of any six-set vanishes. Checking
    // the five-sets through vertex 0 therefore checks every five-set.
    for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
        int mask=1|(1<<a)|(1<<b)|(1<<c)|(1<<d);
        if(!(bad[mask^1]^bad[mask^(1<<a)]^bad[mask^(1<<b)]^bad[mask^(1<<c)]^bad[mask^(1<<d)]))
            return false;
    }
    return true;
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
    Sys best{}; best.r[1][1]=255;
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
            if(cmp<0){row(best.r[i],x,n,f,i,k);continue;}
            const B* src=x.r[f.old[i]];
            int j=0;
            while(src[j]!=a)j++;
            int t=1;
            while(t<k-1){
                j+=step;
                if(j<0)j+=n-1;
                if(j>=n-1)j=0;
                int label=f.label[src[j]];
                if(label==k)continue;
                cmp=label-best.r[i][t++];
                if(cmp!=0)break;
            }
            if(cmp>0)break;
            if(cmp<0)row(best.r[i],x,n,f,i,k);
        }
        if(ties && cmp<=0){if(cmp<0)ties->clear(); ties->push_back(f);}
    }
    return best;
}
struct Side{
    B gap[N]{},tip[N]{};
    uint16_t bad=0,del[N]{};
    bool operator<(const Side& b)const{int comp=memcmp(gap,b.gap,N);
        if(!comp)comp=memcmp(tip,b.tip,N);
        if(comp)return comp<0;
        if(bad!=b.bad)return bad<b.bad;
        return lexicographical_compare(begin(del),end(del),begin(b.del),end(b.del));}
    bool operator==(const Side& b)const{return memcmp(gap,b.gap,N)==0 && memcmp(tip,b.tip,N)==0
        && bad==b.bad && equal(begin(del),end(del),begin(b.del));}
};

struct Flag{Sys core; Side side;
    bool operator<(const Flag& o)const{
        int c=core.cmp(o.core);return c<0 || (c==0 && side<o.side);
    }
    bool operator==(const Flag&)const=default;
};
void flags(const Sys& x,int n,const Score& s,vector<Flag>& out){
    vector<Frame> ties; int k=n-1;
    for(int d=0;d<n;d++){
        Sys core=canon(x,n,d,&ties);
        for(auto& f:ties){
            Side u; u.bad=s.bad;
            row(u.tip,x,n,f,k,-1);
            for(int i=0;i<k;i++){
                u.del[i]=s.del[f.old[i]];
                B tmp[N]{}; row(tmp,x,n,f,i,-1);
                int j=1;while(j<n-1 && tmp[j]!=k)j++;
                check(j<n-1,"tip missing from flag row");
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
    U odd_signature=0;
    bool odd_parent=true;
    U pos[N]{}; // comparison masks at this tip for each insertion of the other tip
    Wing(const Side& t,const Edges& e,int k):s(t){
        int p[N];
        for(int i=0;i<k;i++)p[s.tip[i]]=i;
        U mask=0;
        int bit=0;
        for(int i=0;i<k;i++)for(int j=i+1;j<k;j++,bit++)
            mask|=U(p[i]<p[j])<<bit;
        for(int g=0;g<k;g++){
            mask^=e.touch[s.tip[g]];
            pos[g]=mask;
        }
    }
};
struct Group{
    int k; Sys core; Score sc; Edges e;
    U pref[N][N]{}; // incident pairs whose other endpoint is in positions 0..g
    vector<Wing> w;
    Group(int k,const Sys& core):k(k),core(core),sc(score(core,k)),e(k){
        for(int i=0;i<k;i++){
            U m=0;
            for(int g=0;g<k-1;g++){
                m|=e.touch[i]&e.touch[core.r[i][g]];
                pref[i][g]=m;
            }
        }

    }
    void set_signature(Wing& wing,bool audit_parent)const{
        Sys parent;
        for(int i=0;i<k;i++){
            int next=0;
            for(int j=0;j<k-1;j++){
                parent.r[i][next++]=core.r[i][j];
                if(j==wing.s.gap[i])parent.r[i][next++]=k;
            }
            parent.r[k][i]=wing.s.tip[i];
        }
        if(audit_parent)wing.odd_parent=odd_fives(parent,k+1);
        int p[N][N];
        positions(parent,k+1,p);
        int bit=k-1;
        for(int i=1;i<k;i++)for(int j=i+1;j<k;j++,bit++)
            wing.odd_signature|=U(bad_four(p,0,i,j,k))<<bit;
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

// Each call fixes the common system and the first side in sorted order.
struct Parity{
    U root=0,nonroot=0;
    vector<U> transform;
    explicit Parity(int k):root((1ULL<<(k-1))-1){
        Edges edges(k);
        nonroot=edges.all^root;
        transform.resize(1<<(k-1));
        for(unsigned mask=1;mask<transform.size();mask++){
            int i=countr_zero(mask)+1;
            transform[mask]=transform[mask&(mask-1)]^(edges.touch[i]&nonroot);
        }
    }
    bool all_odd(U bad,const Wing& x,const Wing& y)const{
        if(!x.odd_parent || !y.odd_parent)return false;
        return ((bad^transform[bad&root]^x.odd_signature^y.odd_signature)&nonroot)==nonroot;
    }
};

bool branch_join=true;

template<class Hit>
void run_first(const Group& c,int first,int bound,Stats& stats,Hit&& hit, int second_start=-1,int min_hit=0,const Parity* parity=nullptr,U* odd_hits=nullptr){
    const int k=c.k; const auto& e=c.e;
    const Wing& x=c.w[first]; const Side& a=x.s;
    for(size_t second=second_start<0?first:second_start;second<c.w.size();second++){
        const Wing& y=c.w[second]; const Side& b=y.s;
        stats.pairs++;
        int base=int(a.bad)+b.bad-c.sc.bad, budget=bound-base;
        if(budget<0)continue;
        int lower=max(a.bad,b.bad),need[N],maxneed=0,sum=0;
        for(int i=0;i<k;i++){
            need[i]=lower-a.del[i]-b.del[i]+c.sc.del[i];
            maxneed=max(maxneed,need[i]); sum+=max(0,need[i]);
        }
        if(maxneed>budget || sum>(k-2)*budget)continue;
        U lo=0,hi=0,variable_lo=0,variable_hi=0;
        int ties=0;
        for(int i=0;i<k;i++){
            int u=a.gap[i],v=b.gap[i];
            if(u==v){
                ties|=1<<i;
                variable_lo|=e.low[i];
                variable_hi|=e.hi[i];
            }
            U positive=c.pref[i][u]^c.pref[i][v];
            if(u<=v)positive^=e.touch[i];
            lo|=positive&e.low[i];hi|=positive&e.hi[i];
        }
        const int required=e.count-budget;
        U unavoidable=e.all&~((lo^hi)|variable_lo|variable_hi);
        if(popcount(unavoidable)>budget)continue;
        auto within_degrees=[&](U bad){
            for(int i=0;i<k;i++)if(popcount(bad&e.touch[i])>budget-need[i])return false;
            return true;
        };
        if(k==11 && !within_degrees(unavoidable))continue;

        auto accept=[&](U planar,int mask,int g,int h){
            U bad=e.all^planar;
            int cost=popcount(bad);
            if(cost>budget || base+cost<min_hit)return;
            for(int i=0;i<k;i++)if(cost-popcount(bad&e.touch[i])<need[i])return;
            stats.hits++;
            if(parity && parity->all_odd(bad,x,y)){
                if((stats.hits&16383)==0)check(odd_fives(c.assemble(a,b,mask,g,h),k+2),
                                              "filtered five-set signature mismatch");
                ++*odd_hits;
                return;
            }
            Sys t=c.assemble(a,b,mask,g,h);
            hit(t,base+cost);
        };

        // With many shared gaps, fix the two tip positions first. A planar
        // edge requires opposite tip signs and sets each tied endpoint's bit.
        if(k==11 && branch_join && popcount(unsigned(ties))>=4){
            U fixed_lo=e.all^variable_lo,fixed_hi=e.all^variable_hi;
            for(int g=0;g<k;g++){
                U p=x.pos[g];
                U possible=e.all&~((lo^p)&fixed_lo);
                if(popcount(possible)<required)continue;
                for(int h=0;h<k;h++){
                    U q=y.pos[h];
                    U feasible=possible&(p^q)&~((hi^q)&fixed_hi);
                    if(popcount(feasible)<required || !within_degrees(e.all^feasible))continue;
                    stats.grids++;
                    U need_lo=lo^p,need_hi=hi^q;
                    auto visit=[&](auto&& self,U planar,unsigned remaining,int mask)->void{
                        stats.patterns++;
                        if(popcount(planar)<required)return;
                        if(!remaining){accept(planar,mask,g,h);return;}
                        int i=countr_zero(remaining);
                        unsigned bit=1U<<i;
                        U mismatch=(need_lo&e.low[i])|(need_hi&e.hi[i]);
                        self(self,planar&~mismatch,remaining^bit,mask);
                        self(self,planar&~(e.touch[i]^mismatch),remaining^bit,mask|bit);
                    };
                    visit(visit,feasible,ties,0);
                }
            }
            continue;
        }

        int mask=0;
        for(;;){
            stats.patterns++;
            U both=lo^hi;
            if(popcount(both)>=required){
                stats.grids++;
                for(int g=0;g<k;g++){
                    U ok=both&~(lo^x.pos[g]);
                    if(popcount(ok)<required)continue;
                    for(int h=0;h<k;h++)accept(ok&(lo^y.pos[h]),mask,g,h);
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
namespace fs=std::filesystem;
constexpr unsigned bins=512;
constexpr U compressed_bit=1ULL<<63;
constexpr U disk_limit=400'000'000'000ULL;
constexpr size_t chunk_size=1<<18;
constexpr string_view labels="0123456789ABC";

U mix(U value){
    value=(value^(value>>30))*0xbf58476d1ce4e5b9ULL;
    value=(value^(value>>27))*0x94d049bb133111ebULL;
    return value^(value>>31);
}

U checksum(const void* data,size_t size){
    const auto* bytes=static_cast<const B*>(data);
    U value=0x243f6a8885a308d3ULL^size;
    while(size>=8){
        U word;
        memcpy(&word,bytes,8);
        value=mix(value^word);
        bytes+=8;
        size-=8;
    }
    U tail=0;
    if(size)memcpy(&tail,bytes,size);
    return mix(value^tail);
}

template<int n> constexpr int row_bytes=((n-1)*(n-2)+1)/2;
template<int n> using Key=array<B,row_bytes<n>>;
template<int n> using Record=array<B,row_bytes<n>+1>;
template<int k> using DiskFlag=array<B,8+row_bytes<k>+k+k+1>;

void put(B* packed,int index,int value){
    packed[index/2]|=B(value<<(4*(index%2)));
}
int get(const B* packed,int index){
    return (packed[index/2]>>(4*(index%2)))&15;
}
template<int n> Key<n> pack(const Sys& x){
    Key<n> key{};
    int index=0;
    for(int i=1;i<n;i++)for(int j=1;j<n-1;j++)put(key.data(),index++,x.r[i][j]);
    return key;
}
template<int n> Sys unpack(const B* key){
    Sys x;
    for(int j=0;j<n-1;j++)x.r[0][j]=j+1;
    int index=0;
    for(int i=1;i<n;i++)for(int j=1;j<n-1;j++)x.r[i][j]=get(key,index++);
    return x;
}
template<int k> DiskFlag<k> encode_flag(const Flag& f){
    DiskFlag<k> record{};
    auto core=pack<k>(f.core);
    U hash=checksum(core.data(),core.size());
    memcpy(record.data(),&hash,8);
    memcpy(record.data()+8,core.data(),core.size());
    B* side=record.data()+8+core.size();
    for(int i=0;i<k;i++){
        put(side,2*i,f.side.gap[i]);
        put(side,2*i+1,f.side.tip[i]);
        side[k+i]=f.side.del[i];
    }
    side[2*k]=f.side.bad;
    return record;
}
template<int k> Side decode_flag(const DiskFlag<k>& record){
    Side s;
    const B* side=record.data()+8+row_bytes<k>;
    for(int i=0;i<k;i++){
        s.gap[i]=get(side,2*i);
        s.tip[i]=get(side,2*i+1);
        s.del[i]=side[k+i];
    }
    s.bad=side[2*k];
    return s;
}
unsigned flag_bin(const B* record){
    U hash;
    memcpy(&hash,record,8);
    return hash%bins;
}

Sys parse(const string& line,int n){
    check(line.size()==size_t(n*n-1),"wrong text record length");
    Sys x;
    for(int i=0;i<n;i++){
        unsigned seen=1U<<i;
        for(int j=0;j<n-1;j++){
            auto value=labels.find(line[i*n+j]);
            check(value<size_t(n) && !(seen>>value&1),"invalid row");
            seen|=1U<<value;
            x.r[i][j]=value;
        }
        check(i==n-1 || line[i*n+n-1]==' ',"invalid row delimiter");
    }
    return x;
}

string name(const fs::path& dir,size_t i,string_view suffix){
    return (dir/(to_string(i)+string(suffix))).string();
}
void commit(ofstream& out,const string& path){
    out.close();
    check(bool(out),"error writing file");
    fs::rename(path+".tmp",path);
}
void note(const string& path,const string& message){
    ofstream out(path+".tmp");
    out<<message;
    commit(out,path);
}
string contents(const string& path){
    ifstream in(path);
    check(bool(in),"missing metadata");
    return {istreambuf_iterator<char>(in),istreambuf_iterator<char>()};
}

struct Span{
    U bin, offset, count, hash;
};
static_assert(sizeof(Span)==32);

// A shard holds bucket segments followed by an index. Rename publishes both.
class ShardWriter{
    const string path;
    ofstream file;
    vector<Span> spans;
    U offset=0;
public:
    explicit ShardWriter(const string& path):path(path),file(path+".tmp",ios::binary){
        check(bool(file),"opening shard failed");
    }

    template<class T> void write(unsigned bin,const vector<T>& records,bool compress=false){
        if(records.empty())return;
        U length=records.size()*sizeof(T);
        const char* data=reinterpret_cast<const char*>(records.data());
        U hash=checksum(data,length), count=records.size();
        if(compress && length>=256){
            vector<char> packed(ZSTD_compressBound(length));
            size_t size=ZSTD_compress(packed.data(),packed.size(),data,length,-2);
            check(!ZSTD_isError(size),"shard compression failed");
            if(size<length){
                file.write(packed.data(),size);
                spans.push_back({bin,offset,count|compressed_bit,hash});
                offset+=size;
                check(bool(file),"writing compressed shard failed");
                return;
            }
        }
        file.write(data,length);
        check(bool(file),"writing shard failed");
        spans.push_back({bin,offset,count,hash});
        offset+=length;
    }

    void finish(){
        U count=spans.size();
        if(count)file.write(reinterpret_cast<const char*>(spans.data()),count*sizeof(Span));
        file.write(reinterpret_cast<const char*>(&count),sizeof count);
        commit(file,path);
    }
};

void read_at(int fd,void* target,U length,U offset){
    auto* bytes=static_cast<char*>(target);
    while(length){
        ssize_t got=pread(fd,bytes,length,offset);
        check(got>0,"truncated or unreadable shard");
        bytes+=got;
        length-=got;
        offset+=got;
    }
}

struct File{
    int fd;
    explicit File(const string& path):fd(open(path.c_str(),O_RDONLY)){check(fd>=0,"failed to open data");}
    File(const File&)=delete;
    ~File(){close(fd);}
};

struct Index{
    struct Segment{size_t shard; Span span; U bytes;};
    vector<string> paths;
    array<vector<Segment>,bins> segments;
    explicit Index(const fs::path& dir,size_t jobs,size_t width){
        for(size_t i=0;i<jobs;i++){
            check(fs::exists(name(dir,i,".done")),"missing shard checkpoint");
            auto path=name(dir,i,".bin");
            File file(path);
            U size=fs::file_size(path),count;
            check(size>=8,"missing shard trailer");
            read_at(file.fd,&count,8,size-8);
            check(count<=(size-8)/sizeof(Span),"invalid index count");
            vector<Span> spans(count);
            U end=size-8-count*sizeof(Span);
            if(count)read_at(file.fd,spans.data(),count*sizeof(Span),end);
            check((spans.empty() && end==0) || (!spans.empty() && spans.front().offset==0),
                  "unindexed shard data");
            for(size_t j=0;j<spans.size();j++){
                const auto& s=spans[j];
                U next=j+1<spans.size()?spans[j+1].offset:end;
                U count=s.count&~compressed_bit;
                check(s.bin<bins && s.offset<next && next<=end && count>0,"invalid shard index");
                if(!(s.count&compressed_bit))check(count==(next-s.offset)/width
                    && (next-s.offset)%width==0,"invalid span length");
                segments[s.bin].push_back({i,s,next-s.offset});
            }
            paths.push_back(move(path));
        }
    }

    template<class T> vector<T> load(unsigned bin)const{
        U count=0;
        for(const auto& entry:segments[bin])count+=entry.span.count&~compressed_bit;
        vector<T> records(count);
        U next=0;
        vector<char> compressed;
        unique_ptr<File> file;
        size_t current=paths.size();
        for(const auto& [shard,s,bytes]:segments[bin]){
            if(shard!=current){
                file=make_unique<File>(paths[shard]);
                current=shard;
            }
            auto destination=records.data()+next;
            U count=s.count&~compressed_bit;
            U length=count*sizeof(T);
            if(s.count&compressed_bit){
                compressed.resize(bytes);
                read_at(file->fd,compressed.data(),bytes,s.offset);
                size_t decoded=ZSTD_decompress(destination,length,compressed.data(),bytes);
                check(decoded==length,"shard decompression failed");
            }else read_at(file->fd,destination,length,s.offset);
            check(checksum(destination,length)==s.hash,"shard checksum mismatch");
            next+=count;
        }
        return records;
    }
};

void check_space(){
    U current=0;
    for(const auto& entry:fs::recursive_directory_iterator("."))
        if(entry.is_regular_file())current+=entry.file_size();
    check(current<disk_limit-12'000'000'000ULL,"disk budget nearly exhausted");
    check(fs::space(".").available>12'000'000'000ULL,"insufficient disk space");
}
void setup(const fs::path& dir,const string& config){
    fs::create_directories(dir);
    const auto path=(dir/"config").string();
    if(fs::exists(path))check(contents(path)==config,"checkpoint configuration changed");
    else note(path,config);
    check_space();
}
bool done(const fs::path& dir,size_t i){
    return fs::exists(name(dir,i,".done"));
}

template<class T> void dedup(vector<T>& v){
    sort(v.begin(),v.end());
    v.erase(unique(v.begin(),v.end()),v.end());
}

template<int n> vector<Record<n>> read_table(const fs::path& dir,unsigned bin){
    auto path=name(dir,bin,".bin");
    check(done(dir,bin),"missing table checkpoint");
    U size=fs::file_size(path);
    check(size%sizeof(Record<n>)==0,"truncated table bucket");
    vector<Record<n>> records(size/sizeof(Record<n>));
    File file(path);
    read_at(file.fd,records.data(),size,0);
    ifstream report(name(dir,bin,".done"));
    U index,raw,unique,hash;
    check(bool(report>>index>>raw>>unique>>hash) && index==bin && unique==records.size()
          && hash==checksum(records.data(),size),"table checksum or count mismatch");
    return records;
}

template<int parent> void prepare(const fs::path& input,const fs::path& dir,int parent_bound,bool text){
    constexpr int k=parent-1;
    constexpr size_t text_width=parent*parent;
    string config="flags "+to_string(parent)+" "+to_string(parent_bound)+" "+input.string()+" "+to_string(text)+"\n";
    setup(dir,config);
    size_t num_jobs=bins;
    U lines=0;
    if(text){
        U size=fs::file_size(input);
        check(size%text_width==0,"bad text table size");
        lines=size/text_width;
        num_jobs=(lines+chunk_size-1)/chunk_size;
    }else{
        // A table bucket is divided into evenly addressed work chunks as needed.
        num_jobs=0;
    }
    vector<pair<unsigned,U>> jobs;
    if(!text)for(unsigned bin=0;bin<bins;bin++){
        U bytes=fs::file_size(name(input,bin,".bin"));
        check(bytes%sizeof(Record<parent>)==0,"bad table length");
        U count=bytes/sizeof(Record<parent>);
        for(U i=0;i<count || i==0;i+=chunk_size)jobs.emplace_back(bin,i);
    }
    if(!text)num_jobs=jobs.size();
    cout<<"prepare "<<dir<<" jobs="<<num_jobs<<endl;
    vector<Record<parent>> table;
    unsigned loaded=bins;
    for(size_t job=0;job<num_jobs;job++){
        if(done(dir,job))continue;
        auto start=Clock::now();
        size_t count;
        U begin;
        vector<char> raw;
        if(text){
            begin=job*chunk_size;
            count=min<U>(lines-begin,chunk_size);
            raw.resize(count*text_width);
            File file(input.string());
            read_at(file.fd,raw.data(),raw.size(),begin*text_width);
        }else{
            auto [bin,offset]=jobs[job];
            if(loaded!=bin){table=read_table<parent>(input,bin);loaded=bin;}
            begin=offset;
            count=min<U>(table.size()-begin,chunk_size);
        }
        constexpr int workers=8;
        using Buckets=array<vector<DiskFlag<k>>,bins>;
        vector<Buckets> output(workers);
        #pragma omp parallel num_threads(workers)
        {
            auto& local=output[omp_get_thread_num()];
            vector<Flag> one;
            #pragma omp for schedule(static)
            for(size_t i=0;i<count;i++){
                Sys x;
                int expected=-1;
                if(text){
                    const auto pos=raw.data()+i*text_width;
                    check(pos[text_width-1]=='\n',"wrong line ending");
                    x=parse(string(pos,text_width-1),parent);
                }else{
                    const auto& row=table[begin+i];
                    x=unpack<parent>(row.data()+1);
                    expected=row[0];
                }
                Score s=score(x,parent);
                check(expected<0 || expected==s.bad,"incorrect source score");
                if(s.bad>parent_bound)continue;
                one.clear();
                flags(x,parent,s,one);
                for(const auto& f:one){
                    auto record=encode_flag<k>(f);
                    local[flag_bin(record.data())].push_back(record);
                }
            }
        }
        ShardWriter writer(name(dir,job,".bin"));
        U total=0;
        vector<DiskFlag<k>> bucket;
        for(unsigned bin=0;bin<bins;bin++){
            bucket.clear();
            for(const auto& worker:output){
                const auto& records=worker[bin];
                bucket.insert(bucket.end(),records.begin(),records.end());
            }
            writer.write(bin,bucket,parent>=12);
            total+=bucket.size();
        }
        writer.finish();
        ostringstream report;
        report<<job<<' '<<count<<' '<<total<<' '<<seconds(start)<<'\n';
        note(name(dir,job,".done"),report.str());
        if(job%16==0)check_space();
        cout<<"prepared "<<report.str()<<flush;
    }
    note((dir/"complete").string(),to_string(num_jobs)+"\n");
}

constexpr size_t buffer_bytes=1<<23;
template<int n> class HitWriter{
    const fs::path& dir;
    const unsigned job,worker;
    array<vector<Record<n>>,bins> buffer;
    size_t buffered=0;
    unique_ptr<ShardWriter> writer;
public:
    HitWriter(const fs::path& dir,unsigned job,unsigned worker):dir(dir),job(job),worker(worker){}
    string path()const{return name(dir,job,"."+to_string(worker)+".part");}
    void add(const Sys& x,int score){
        auto key=pack<n>(canon(x,n));
        unsigned bin=checksum(key.data(),key.size())%bins;
        Record<n> record;
        record[0]=score;
        copy(key.begin(),key.end(),record.begin()+1);
        buffer[bin].push_back(record);
        buffered+=record.size();
        if(buffered>=buffer_bytes)flush();
    }
    void flush(){
        if(!writer)writer=make_unique<ShardWriter>(path());
        for(unsigned bin=0;bin<bins;bin++){
            writer->write(bin,buffer[bin]);
            buffer[bin].clear();
        }
        buffered=0;
    }
    void finish(){
        flush();
        writer->finish();
    }
};

// Merge worker shards without retaining their payloads in RAM.
void merge_parts(const fs::path& dir,unsigned bin,unsigned workers){
    auto output=name(dir,bin,".bin");
    ofstream out(output+".tmp",ios::binary);
    vector<Span> all;
    vector<char> buffer(1<<20);
    U offset=0;
    for(unsigned i=0;i<workers;i++){
        auto path=name(dir,bin,"."+to_string(i)+".part");
        File file(path);
        U size=fs::file_size(path),count;
        read_at(file.fd,&count,8,size-8);
        vector<Span> spans(count);
        U end=size-8-count*sizeof(Span);
        if(count)read_at(file.fd,spans.data(),count*sizeof(Span),end);
        for(auto s:spans){
            s.offset+=offset;
            all.push_back(s);
        }
        for(U pos=0;pos<end;pos+=buffer.size()){
            U length=min<U>(end-pos,buffer.size());
            read_at(file.fd,buffer.data(),length,pos);
            out.write(buffer.data(),length);
        }
        offset+=end;
    }
    U count=all.size();
    if(count)out.write(reinterpret_cast<const char*>(all.data()),count*sizeof(Span));
    out.write(reinterpret_cast<const char*>(&count),8);
    commit(out,output);
    for(unsigned i=0;i<workers;i++)fs::remove(name(dir,bin,"."+to_string(i)+".part"));
}

template<int n> struct Tally{
    Stats stats;
    array<U,256> histogram{};
    U odd_hits=0;
};

template<int n> void join(const fs::path& input,const fs::path& dir,int bound,const vector<unsigned>& selected,
          int min_hit=0,int min_parent=0,const fs::path& extra={},int parity_filter=0){
    constexpr int k=n-2;
    constexpr int workers=8;
    constexpr size_t core_width=8+row_bytes<k>;
    string config="join "+to_string(n)+" "+to_string(bound)+" "+input.string();
    if(min_hit || min_parent || !extra.empty())config+=" "+to_string(min_hit)+" "+to_string(min_parent)+" "+extra.string();
    if(parity_filter)config+=" odd-fives="+to_string(parity_filter);
    setup(dir,config+"\n");
    Parity parity(k);
    Index index(input,stoull(contents((input/"complete").string())),sizeof(DiskFlag<k>));
    unique_ptr<Index> extra_index;
    if(!extra.empty())extra_index=make_unique<Index>(extra,stoull(contents((extra/"complete").string())),sizeof(DiskFlag<k>));
    for(unsigned bin:selected){
        if(done(dir,bin))continue;
        auto start=Clock::now();
        auto records=index.load<DiskFlag<k>>(bin);
        U raw=records.size(),input_hash=checksum(records.data(),raw*sizeof(DiskFlag<k>));
        if(extra_index){
            auto extension=extra_index->load<DiskFlag<k>>(bin);
            input_hash=mix(input_hash^checksum(extension.data(),extension.size()*sizeof(DiskFlag<k>)));
            records.insert(records.end(),extension.begin(),extension.end());
            raw=records.size();
        }
        for(const auto& record:records)check(flag_bin(record.data())==bin,"misbucketed flag");
        dedup(records);
        vector<pair<size_t,size_t>> small;
        vector<pair<size_t,size_t>> large;
        for(size_t begin=0,end=0;begin<records.size();begin=end){
            end=begin+1;
            while(end<records.size() && !memcmp(records[begin].data(),records[end].data(),core_width))end++;
            (end-begin<2048?small:large).emplace_back(begin,end);
        }
        double setup_seconds=seconds(start);
        auto build=[&](size_t begin,size_t end){
            Group core(k,unpack<k>(records[begin].data()+8));
            core.w.reserve(end-begin);
            for(size_t i=begin;i<end;i++)core.w.emplace_back(decode_flag<k>(records[i]),core.e,k);
            if(parity_filter)for(auto& w:core.w)core.set_signature(w,parity_filter==2);
            if(min_parent)partition(core.w.begin(),core.w.end(),[&](const Wing& w){return w.s.bad<min_parent;});
            return core;
        };
        vector<Tally<n>> tallies(workers);
        vector<unique_ptr<HitWriter<n>>> writers;
        for(int i=0;i<workers;i++)writers.push_back(make_unique<HitWriter<n>>(dir,bin,i));
        auto boundary=[&](const Group& core){
            if(!min_parent)return size_t(0);
            return size_t(partition_point(core.w.begin(),core.w.end(),[&](const Wing& w){
                return w.s.bad<min_parent;
            })-core.w.begin());
        };
        auto work=[&](const Group& core,size_t first,size_t split){
            int worker=omp_get_thread_num();
            auto& t=tallies[worker];
            run_first(core,first,bound,t.stats,[&](const Sys& x,int s){
                if(s>=min_hit){
                    if(parity_filter)check(!odd_fives(x,n),"five-set signature mismatch");
                    t.histogram[s]++;
                    writers[worker]->add(x,s);
                }
            },max(first,split),min_hit,parity_filter?&parity:nullptr,&t.odd_hits);
        };
        #pragma omp parallel num_threads(workers)
        {
            #pragma omp for schedule(dynamic,16)
            for(size_t i=0;i<small.size();i++){
                auto [begin,end]=small[i];
                auto core=build(begin,end);
                size_t split=boundary(core);
                for(size_t j=0;j<core.w.size();j++)work(core,j,split);
            }
        }
        for(auto [begin,end]:large){
            auto core=build(begin,end);
            size_t split=boundary(core);
            #pragma omp parallel for num_threads(workers) schedule(dynamic,16)
            for(size_t j=0;j<core.w.size();j++)work(core,j,split);
        }
        #pragma omp parallel for num_threads(workers) schedule(static,1)
        for(int i=0;i<workers;i++)writers[i]->finish();
        merge_parts(dir,bin,workers);
        Stats total;
        array<U,256> histogram{};
        for(const auto& t:tallies){
            total.add(t.stats);
            for(int i=0;i<256;i++)histogram[i]+=t.histogram[i];
        }
        U expected=0,largest=0,omitted=0;
        auto count_pairs=[&](const auto& ranges){
            for(auto [begin,end]:ranges){
                U size=end-begin;
                expected+=size*(size+1)/2;
                largest=max(largest,size);
                if(min_parent){
                    U low_count=0;
                    for(size_t i=begin;i<end;i++)low_count+=records[i].back()<min_parent;
                    omitted+=low_count*(low_count+1)/2;
                }
            }
        };
        count_pairs(small);
        count_pairs(large);
        check(total.pairs+omitted==expected,"pair count disagreement");
        U emitted=accumulate(histogram.begin(),histogram.end(),U(0));
        if(parity_filter){
            U odd=0;
            for(const auto& t:tallies)odd+=t.odd_hits;
            check(emitted+odd==total.hits,"parity-filtered hits do not reconcile");
        }
        ostringstream report;
        report<<bin<<' '<<raw<<' '<<input_hash<<' '<<records.size()<<' '<<small.size()+large.size()
              <<' '<<largest<<' '<<total.pairs<<' '<<total.patterns<<' '<<total.grids<<' '<<total.hits
              <<' '<<setup_seconds<<' '<<seconds(start)<<' '<<omitted<<' '<<emitted;
        for(int i=0;i<256;i++)if(histogram[i])report<<' '<<i<<'='<<histogram[i];
        report<<'\n';
        note(name(dir,bin,".done"),report.str());
        cout<<"joined "<<dir<<' '<<report.str()<<flush;
        check_space();
    }
}

template<int n> void finish_table(const fs::path& input,const fs::path& dir,const vector<unsigned>& selected){
    check(!selected.empty(),"no source buckets");
    fs::path indexed=input;
    size_t count=bins;
    if(selected.size()!=bins){
        indexed=dir/"sample-index";
        fs::create_directories(indexed);
        count=selected.size();
        for(size_t i=0;i<count;i++){
            auto source=fs::absolute(name(input,selected[i],".bin"));
            auto dest=name(indexed,i,".bin");
            if(!fs::exists(dest))fs::create_symlink(source,dest);
            note(name(indexed,i,".done"),to_string(selected[i])+"\n");
        }
    }
    string config="dedup "+to_string(n)+" "+input.string();
    for(unsigned bin:selected)config+=" "+to_string(bin);
    setup(dir,config+"\n");
    Index index(indexed,count,sizeof(Record<n>));
    array<U,256> histogram{};
    U total=0,all_raw=0;
    for(unsigned bin=0;bin<bins;bin++){
        if(!done(dir,bin)){
            auto records=index.load<Record<n>>(bin);
            U raw=records.size();
            dedup(records);
            array<U,256> hist{};
            for(const auto& r:records){
                check(checksum(r.data()+1,r.size()-1)%bins==bin,"misbucketed hit");
                hist[r[0]]++;
            }
            string path=name(dir,bin,".bin");
            ofstream file(path+".tmp",ios::binary);
            file.write(reinterpret_cast<const char*>(records.data()),records.size()*sizeof(Record<n>));
            commit(file,path);
            ostringstream report;
            report<<bin<<' '<<raw<<' '<<records.size()<<' '<<checksum(records.data(),records.size()*sizeof(Record<n>));
            for(int s=0;s<256;s++)if(hist[s])report<<' '<<s<<'='<<hist[s];
            report<<'\n';
            note(name(dir,bin,".done"),report.str());
        }
        ifstream report(name(dir,bin,".done"));
        U id,raw,classes,hash;
        check(bool(report>>id>>raw>>classes>>hash) && id==bin,"invalid table report");
        check(fs::file_size(name(dir,bin,".bin"))==classes*sizeof(Record<n>),"wrong table size");
        string field;
        U hist_sum=0;
        while(report>>field){
            auto sep=field.find('=');
            int score=stoi(field.substr(0,sep));
            U freq=stoull(field.substr(sep+1));
            histogram.at(score)+=freq;
            hist_sum+=freq;
        }
        check(hist_sum==classes,"table histogram mismatch");
        total+=classes;
        all_raw+=raw;
    }
    ostringstream summary;
    summary<<"order "<<n<<" cores_buckets "<<selected.size()<<" raw "<<all_raw<<" classes "<<total;
    for(int i=0;i<256;i++)if(histogram[i])summary<<' '<<i<<'='<<histogram[i];
    summary<<'\n';
    note((dir/"complete").string(),summary.str());
    cout<<summary.str();
}

vector<unsigned> all_bins(){
    vector<unsigned> result(bins);
    iota(result.begin(),result.end(),0);
    return result;
}
vector<unsigned> sample_bins(unsigned count,U seed){
    auto ids=all_bins();
    check(count>0 && count<=bins,"bad sample size");
    mt19937_64 random(seed);
    shuffle(ids.begin(),ids.end(),random);
    ids.resize(count);
    sort(ids.begin(),ids.end());
    return ids;
}

vector<Sys> seed(){
    vector<Sys> result;
    for(int mask=0;mask<16;mask++){
        Sys x;
        for(int i=0;i<4;i++){
            for(int j=0,t=0;j<4;j++)if(i!=j)x.r[i][t++]=j;
            if(mask>>i&1)swap(x.r[i][1],x.r[i][2]);
        }
        result.push_back(canon(x,4));
    }
    dedup(result);
    return result;
}

void lower(const fs::path& dir,bool wide){
    fs::create_directories(dir);
    auto parents=seed();
    int cut[]={0,0,0,0,1,1,5,11,22,39,65};
    if(wide){cut[9]=40;cut[10]=66;}
    for(int n=5;n<=10;n++){
        vector<Flag> aligned;
        for(const auto& x:parents)flags(x,n-1,score(x,n-1),aligned);
        dedup(aligned);
        vector<size_t> boundaries;
        for(size_t i=0;i<aligned.size();i++)
            if(!i || !(aligned[i-1].core==aligned[i].core))boundaries.push_back(i);
        boundaries.push_back(aligned.size());
        vector<vector<Sys>> output(8);
        #pragma omp parallel for num_threads(8) schedule(dynamic,4)
        for(size_t i=0;i<boundaries.size()-1;i++){
            Group core(n-2,aligned[boundaries[i]].core);
            for(size_t j=boundaries[i];j<boundaries[i+1];j++)
                core.w.emplace_back(aligned[j].side,core.e,n-2);
            vector<Sys> found;
            Stats stats;
            for(size_t j=0;j<core.w.size();j++)run_first(core,j,cut[n],stats,[&](const Sys& x,int b){
                check(score(x,n).bad==b,"lower direct score disagrees");
                found.push_back(canon(x,n));
            });
            dedup(found);
            auto& local=output[omp_get_thread_num()];
            local.insert(local.end(),found.begin(),found.end());
        }
        parents.clear();
        for(auto& local:output)parents.insert(parents.end(),local.begin(),local.end());
        dedup(parents);
        map<int,U> hist;
        auto path=name(dir,n,".txt");
        ofstream out(path+".tmp");
        for(const auto& x:parents){
            hist[score(x,n).bad]++;
            out<<show(x,n)<<'\n';
        }
        commit(out,path);
        cout<<"lower "<<n<<" classes "<<parents.size();
        for(auto [b,count]:hist)cout<<' '<<b<<'='<<count;
        cout<<endl;
    }
}

template<int n> void export_rows(const fs::path& dir){
    for(unsigned bin=0;bin<bins;bin++)
        for(const auto& row:read_table<n>(dir,bin))
            cout<<int(row[0])<<' '<<show(unpack<n>(row.data()+1),n)<<'\n';
    check(bool(cout),"export failed");
}

template<int n> void check_census(const fs::path& dir,const string& path){
    // Every generated key must appear in the sorted immutable reference file.
    File file(path);
    constexpr size_t width=n*n;
    U length=fs::file_size(path);
    check(length%width==0,"invalid reference length");
    vector<char> raw(length);
    read_at(file.fd,raw.data(),length,0);
    U seen=0;
    for(unsigned bin=0;bin<bins;bin++){
        for(const auto& row:read_table<n>(dir,bin)){
            string target=show(unpack<n>(row.data()+1),n);
            U first=0,last=length/width;
            while(first<last){
                U middle=(first+last)/2;
                if(memcmp(raw.data()+middle*width,target.data(),width-1)<0)first=middle+1;
                else last=middle;
            }
            check(first<length/width && !memcmp(raw.data()+first*width,target.data(),width-1),
                  "generated class missing from reference");
            seen++;
        }
    }
    check(seen==length/width,"different reference class count");
    cout<<"reference matched "<<seen<<" classes at order "<<n<<endl;
}

template<int n> void parity_table(const fs::path& dir){
    U total=0,even=0;
    for(unsigned bin=0;bin<bins;bin++){
        auto records=read_table<n>(dir,bin);
        U bad=0;
        #pragma omp parallel for num_threads(8) reduction(+:bad) schedule(static)
        for(size_t i=0;i<records.size();i++)
            bad+=!odd_fives(unpack<n>(records[i].data()+1),n);
        total+=records.size();
        even+=bad;
        cout<<bin<<' '<<records.size()<<' '<<bad<<'\n';
    }
    cout<<"five-set audit: "<<total<<" classes, "<<even<<" with an even-scoring five-set"<<endl;
    check(even==0,"parent tables contain even-scoring five-sets");
}

void plants(const string& path){
    ifstream file(path);
    check(bool(file),"missing plants");
    int expected;
    string line;
    size_t count=0;
    while(file>>expected){
        getline(file,line);
        check(line.size()>1 && line[0]==' ',"invalid plant");
        Sys target=parse(line.substr(1),13);
        check(canon(target,13)==target,"independent plant canonical form disagrees");
        Score scores=score(target,13);
        check(scores.bad==expected,"independent plant score disagrees");
        array<int,13> ranks;
        iota(ranks.begin(),ranks.end(),0);
        stable_sort(ranks.begin(),ranks.end(),[&](int a,int b){return scores.del[a]<scores.del[b];});
        auto a=canon(target,13,ranks[0]);
        auto b=canon(target,13,ranks[1]);
        auto common=canon(a,12,0);
        vector<Flag> first,second;
        flags(a,12,score(a,12),first);
        flags(b,12,score(b,12),second);
        set<Sys> second_cores;
        for(const auto& f:second)second_cores.insert(f.core);
        set<Sys> tested;
        bool found=false;
        Stats stats;
        for(const auto& f:first){
            if(found || !second_cores.contains(f.core) || !tested.insert(f.core).second)continue;
            common=f.core;
            vector<Side> sides;
            for(const auto* collection:{&first,&second})
                for(const auto& side:*collection)if(side.core==common)sides.push_back(side.side);
            dedup(sides);
            Group group(11,common);
            for(const auto& side:sides)group.w.emplace_back(side,group.e,11);
            for(size_t i=0;i<group.w.size() && !found;i++)run_first(group,i,expected,stats,[&](const Sys& x,int b){
                if(!found && b==expected && canon(x,13)==target)found=true;
            });
        }
        check(found,"planted system missing");
        cout<<"plant "<<++count<<" score "<<expected<<" parents "<<scores.del[ranks[0]]<<' '
            <<scores.del[ranks[1]]<<" cores "<<tested.size()<<" pairs "<<stats.pairs<<" recovered"<<endl;
    }
    check(file.eof() && count>0,"bad plant file");
}

int main(int argc,char** argv){
    try{
        check(argc>=3,"commands: lower, prepare, join, dedup, export, reference, sample-ids");
        string mode=argv[1];
        if(const char* kernel=getenv("ROT_KERNEL"))branch_join=string_view(kernel)!="gray";
        if(mode=="lower"){check(argc==3 || (argc==4 && string(argv[3])=="wide"),"lower DIR [wide]");
            lower(argv[2],argc==4);return 0;}
        if(mode=="plants"){check(argc==3,"plants FILE");plants(argv[2]);return 0;}
        if(mode=="sample-ids"){
            check(argc==4,"sample-ids COUNT SEED");
            for(unsigned id:sample_bins(stoul(argv[2]),stoull(argv[3])))cout<<id<<' ';
            cout<<'\n';
            return 0;
        }
        int n=stoi(argv[2]);
        auto dispatch=[&]<int order>(){
            if(mode=="prepare"){
                check(argc==7,"prepare N SOURCE DIRECTORY PARENT_BOUND text|packed");
                check(string(argv[6])=="text" || string(argv[6])=="packed","bad format");
                prepare<order-1>(argv[3],argv[4],stoi(argv[5]),string(argv[6])=="text");
            }else if(mode=="join" || mode=="delta" || mode=="parity-join" || mode=="dedup"){
                check(argc>=5,"join N FLAGS HITS BOUND [IDS...] or dedup N HITS TABLE [IDS...]");
                int arg=mode=="join"?6:mode=="delta"?9:mode=="parity-join"?10:5;
                check(argc>=arg,"missing cutoff");
                vector<unsigned> ids;
                for(int i=arg;i<argc;i++){
                    unsigned id=stoul(argv[i]);
                    check(id<bins,"bad bucket");
                    ids.push_back(id);
                }
                if(ids.empty())ids=all_bins();
                else{
                    size_t before=ids.size();
                    dedup(ids);
                    check(ids.size()==before,"duplicate bucket");
                }
                if(mode=="join" || mode=="delta" || mode=="parity-join"){
                    int bound=stoi(argv[5]);
                    check(0<=bound && bound<256,"invalid bound");
                    if(mode=="delta" || mode=="parity-join"){
                        int min_hit=stoi(argv[6]),min_parent=stoi(argv[7]);
                        check(0<=min_hit && min_hit<=bound && 0<=min_parent && min_parent<256,"bad delta bounds");
                        fs::path extra;
                        if(string(argv[8])!="-")extra=argv[8];
                        int parity_filter=mode=="parity-join"?stoi(argv[9]):0;
                        check(0<=parity_filter && parity_filter<=2,"bad parity mode");
                        join<order>(argv[3],argv[4],bound,ids,min_hit,min_parent,extra,parity_filter);
                    }else join<order>(argv[3],argv[4],bound,ids);
                }else finish_table<order>(argv[3],argv[4],ids);
            }else if(mode=="odd-fives"){
                check(argc==4,"odd-fives N TABLE");
                parity_table<order>(argv[3]);
            }else if(mode=="export"){
                check(argc==4,"export N TABLE");
                export_rows<order>(argv[3]);
            }else if(mode=="reference"){
                check(argc==5,"reference N TABLE SOURCE");
                check_census<order>(argv[3],argv[4]);
            }else throw runtime_error("unknown command");
        };
        switch(n){
            case 11: dispatch.template operator()<11>();break;
            case 12: dispatch.template operator()<12>();break;
            case 13: dispatch.template operator()<13>();break;
            default: throw runtime_error("unsupported order");
        }
    }catch(const exception& e){
        cerr<<"ERROR: "<<e.what()<<endl;
        return 1;
    }
}
