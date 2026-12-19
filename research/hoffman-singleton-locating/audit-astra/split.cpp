// Run with assertions enabled. Reads only graph.txt, writes four-class SAT cubes.
#include "catalog.hpp"
#include "permutations.hpp"
#include "profiles.hpp"
#include <omp.h>
// For each ordered triple of types group possible fourth types, recording
// the largest total number of missing bits permitted in the last 2 columns.
using Tail=map<int,int>;
using Tree=map<int,map<int,map<int,Tail>>>;
Tree tree;
struct Job{
    int a;
    Color A;
    vector<const Perm*> stab;
};
vector<Job> jobs;
void schedule(){
    for(auto& p:allowed){
        int& cap=tree[p[0]][p[1]][p[2]][p[3]];
        cap=max(cap,types[p[4]].m+types[p[5]].m);
    }
    for(auto& [a,nodes]:tree){
        // No assumption of closure. A skipped set has a smaller preimage.
        auto& choices=*types[a].list;
        sort(choices.begin(),choices.end(),[](Color x,Color y){return x.c<y.c;});
        unordered_set<Set> covered;
        for(Color A:choices)if(!covered.contains(A.c)){
            Job job{a,A,{}};
            for(auto& p:perms){
                Set h=image(p,A.c);
                covered.insert(h);
                if(h==A.c)job.stab.push_back(&p);
            }
            jobs.push_back(move(job));
        }
        assert(covered.size()==choices.size());
    }
    cout<<tree.size()<<" initial kinds, "<<jobs.size()<<" initial representatives"<<endl;
    for(size_t i=0;i<jobs.size();++i){
        auto& j=jobs[i];
        cout<<"job "<<i<<" "<<j.a<<" "<<j.A.c<<" "<<j.stab.size()<<"\n";
    }
    cout.flush();
}
// An index stores a bitset per vertex, bit 1 indicating compatibility.
struct List {
    vector<Color> v;
    vector<array<Set,50>> ok;
    void build(){
        ok.resize((v.size()+63)/64);
        for(size_t g=0;g<ok.size();g++){
            int n=min(size_t(64),v.size()-64*g);
            ok[g].fill(n==64?~Set(0):bit(n)-1);
            for(int j=0;j<n;j++){
                for(Set c=v[64*g+j].c;c;c&=c-1)ok[g][low(c)]^=bit(j);
            }
        }
    }
    template<typename F>
    void select(Set s,F f)const{
        assert(s);
        int pos[50],n=0;
        for(;s;s&=s-1)pos[n++]=low(s);
        size_t offset=0;
        for(auto& r:ok){
            Set z=r[pos[0]];
            for(int i=1;i<n;i++)z&=r[pos[i]];
            for(;z;z&=z-1)f(v[offset+low(z)]);
            offset+=64;
        }
    }
};
// For a set R compute the masks of vertices of R-degree >=1, >=2, >=3.
struct Levels{
    Set one=0,two=0,three=0;
    void append(Levels t){
        three|=t.three|(two&t.one)|(one&t.two);
        two|=t.two|(one&t.one);
        one|=t.one;
    }
};
Levels table[5][1024];
void initDegrees(){
    for(int i=0;i<5;i++)for(int w=1;w<1024;w++){
        auto t=table[i][w&(w-1)];
        t.append({adj[10*i+low(w)],0,0});
        table[i][w]=t;
    }
}
inline Levels degree(Set R){
    Levels d;
    for(int i=0;i<5;i++)d.append(table[i][(R>>(10*i))&1023]);
    return d;
}
constexpr int impossible=1000;
template<int K> int bound(const array<Color,4>& cols,Set R){
    static_assert(K==3||K==4);
    // Partition by known neighbourhood signatures (own bit constant in each group).
    Set bins[1<<K];
    bins[0]=all;
    for(int i=0;i<K;i++){
        for(int j=0;j<(1<<i);j++){
            bins[j+(1<<i)]=bins[j]&cols[i].m;
            bins[j]&=~cols[i].m;
        }
    }
    Levels d=degree(R);
    int total=0;
    for(Set block:bins)if(block){
        Set seen=block&d.one, isolated=block&~d.one;
        int p=sizeOf(seen&R),z=sizeOf(isolated&R);
        if constexpr(K==3){
            if(p>9||z>3)return impossible;
            int t=sizeOf(seen&R&~d.two);
            if(t>6)return impossible;
            total+=2*z+max(p-3,t);
        }else{
            if(p>2||z>2)return impossible;
            total+=z;
        }
        for(int i=0;i<K;i++){
            Set cell=cols[i].c&block;
            if(!cell) continue;
            p=sizeOf(cell&seen);z=sizeOf(cell&isolated);
            if(z>1)return impossible;
            int t=sizeOf(cell&seen&~d.two); // positive degree, exactly one
            if constexpr(K==3){
                int h=bool(cell&d.three);
                if(p>6+h||t>3)return impossible;
                total+=3*z+(p-h)+max(t,p-h-3);
            }else{
                if(p>3||t>2)return impossible;
                total+=2*z+max(t,p-1);
            }
        }
    }
    return total;
}
using Stats=array<uint64_t,5>;
Stats run(int id,string dir){
    auto start=omp_get_wtime();
    const auto& [a,A,stab]=jobs[id];
    ofstream file(dir+"/"+to_string(id)+".txt");
    file.exceptions(ios::failbit|ios::badbit);
    Stats count{};
    array<Color,4> cols{A};
    map<int,List> bank;
    auto compatible=[&](int k)->const List&{
        auto [it,fresh]=bank.try_emplace(k);
        if(fresh){
            for(auto x:*types[k].list)if(!(x.c&A.c))it->second.v.push_back(x);
            it->second.build();
        }
        return it->second;
    };
    for(auto& [b,options]:as_const(tree).at(a)){
        for(auto B:compatible(b).v){
            if(a==b && B.c<A.c)continue;
            bool keep=true;
            for(auto p:stab)if(image(*p,B.c)<B.c){keep=false;break;}
            if(!keep)continue;
            ++count[0];cols[1]=B;
            Set rest=all&~(A.c|B.c);
            map<int,List> cache;
            for(auto& [c,tails]:options){
                int limit=0;
                for(auto [k,cap]:tails)limit=max(limit,cap+types[k].m);
                compatible(c).select(B.c,[&](Color C){
                    if(b==c && B.c>C.c)return;
                    ++count[1];cols[2]=C;
                    Set free=rest&~C.c;
                    int due=bound<3>(cols,free);
                    if(due>limit)return;
                    ++count[2];
                    for(auto [k,cap]:tails){
                        if(due>cap+types[k].m)continue;
                        auto [it,fresh]=cache.try_emplace(k);
                        if(fresh){
                            compatible(k).select(B.c,[&](Color D){it->second.v.push_back(D);});
                            it->second.build();
                        }
                        it->second.select(C.c,[&](Color D){
                            if(c==k && C.c>D.c)return;
                            ++count[3];cols[3]=D;
                            if(bound<4>(cols,free&~D.c)>cap)return;
                            ++count[4];
                            file<<A.c<<" "<<B.c<<" "<<C.c<<" "<<D.c<<"\n";
                        });
                    }
                });
            }
        }
    }
    file.close();
    #pragma omp critical
    {
        cout<<"done "<<id;
        for(auto n:count)cout<<" "<<n;
        cout<<" "<<omp_get_wtime()-start<<" s"<<endl;
    }
    return count;
}
int main(int argc,char**argv){
    if(argc<2 || argc>3)return 2;
    graph();getPerms();grow(0,all,0);setup();initDegrees();schedule();
    if(argc==3){run(stoi(argv[2]),argv[1]);return 0;}
    vector<Stats> stats(jobs.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=int(jobs.size())-1;i>=0;i--)stats[i]=run(i,argv[1]);
    Stats total{};
    for(auto s:stats)for(int i=0;i<5;i++)total[i]+=s[i];
    cout<<"TOTAL";
    for(auto n:total)cout<<" "<<n;
    cout<<endl;
}
