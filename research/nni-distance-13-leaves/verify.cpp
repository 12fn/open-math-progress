// Certificate checker. Input = a source, a far tree, a layer census and
// an optional binary array of proposed labels. Visits ternary nodes.
// Can also reconstruct the array using successive scans of all triangles.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;

using index_t = uint32_t;
using size64 = uint64_t;
using byte_t = unsigned char;
[[noreturn]] void fail(const char *reason) {
    cerr << "REJECT: " << reason << endl;
    exit(1);
}
void check(bool good,const char *reason) { if(!good) fail(reason); }

struct Family;
struct Range {
    Family *left, *right;
    index_t begin;
};
struct Family {
    string name; // sorted descending
    size64 count=0;
    vector<Range> ranges;
    vector<array<index_t,3>> small;
    struct Triple {
        index_t nx,ny,nz;
        // Rank of each resolution, either an affine form or two pairing operations.
        struct Pairing {
            index_t start, p,q;
            index_t operator()(index_t a,index_t b)const{
                if(p) return start+p*a+q*b;
                size64 h=max(a,b);
                return start+index_t(h*(h+1)/2)+min(a,b);
            }
        };
        struct Plan { Pairing inner,outer; } plan[3];
        struct Form { index_t offset, step[3]; } form[3];
        bool linear;
    };
    vector<Triple> top;
};
using Triple=Family::Triple;
map<string,Family> catalog;
string combine(string a,const string& b){
    a+=b;
    sort(a.rbegin(),a.rend());
    return a;
}
Triple::Pairing pair_rule(Family *a,Family *b){
    auto &v=catalog.at(combine(a->name,b->name)).ranges;
    bool rev=b->name<a->name;
    Family *first=rev?b:a;
    auto it=lower_bound(v.begin(),v.end(),first,
        [](const Range &r,Family *x){return r.left->name<x->name;});
    check(it!=v.end() && it->left==first && it->right==(rev?a:b),"missing split");
    index_t n=it->right->count;
    if(a==b) return {it->begin,0,0};
    return {it->begin,rev?1:n,rev?n:1};
}

void prepare(const string &all){
    // Enumerate subbags, including split choices, by subsets of occurrences.
    for(unsigned i=1;i<(1u<<all.size());++i){
        string key;
        for(unsigned j=0;j<all.size();++j) if((i>>j)&1)key+=all[j];
        catalog[key].name=key;
    }
    // Strict subbags precede their containers in this order.
    for(auto &[key,f]:catalog){
        if(key.size()==1){f.count=1;continue;}
        set<pair<string,string>> pairs;
        for(unsigned m=1;m+1<(1u<<key.size());++m){
            string u,v;
            for(unsigned j=0;j<key.size();++j)
                (((m>>j)&1)?u:v)+=key[j];
            if(u<=v)pairs.emplace(u,v);
        }
        for(auto &[u,v]:pairs){
            Family &a=catalog.at(u), &b=catalog.at(v);
            check(a.count && b.count,"bad order");
            f.ranges.push_back({&a,&b,index_t(f.count)});
            f.count+=u==v?a.count*(a.count+1)/2:a.count*b.count;
            check(f.count<UINT32_MAX,"rank overflow");
        }
    }
    for(auto &[key,f]:catalog){
        // If X <= Y <= Z then X < Y+Z.
        for(auto [a,bc,unused]:f.ranges)
            for(auto [b,c,other]:bc->ranges) if(a->name<=b->name){
                Family *s[3]={a,b,c};
                Triple t{};
                t.nx=a->count; t.ny=b->count; t.nz=c->count;
                t.linear=true;
                for(int i=0;i<3;++i){
                    int j=(i+1)%3,k=(i+2)%3;
                    auto inner=pair_rule(s[j],s[k]);
                    auto outer=pair_rule(s[i],&catalog.at(combine(s[j]->name,s[k]->name)));
                    t.plan[i]={inner,outer};
                    if(!inner.p || !outer.p)t.linear=false;
                    t.form[i].offset=outer.start+outer.q*inner.start;
                    t.form[i].step[i]=outer.p;
                    t.form[i].step[j]=outer.q*inner.p;
                    t.form[i].step[k]=outer.q*inner.q;
                }
                f.top.push_back(t);
            }
    }
}

template<class Emit>
void resolutions(const Triple &t,Emit emit){
    // All choices of the three child trees. Duplication is harmless.
    if(t.linear){
        for(index_t i=0;i<t.nx;i++)for(index_t j=0;j<t.ny;j++){
            index_t r[3];
            for(int k=0;k<3;k++){
                auto &v=t.form[k];
                r[k]=v.offset+v.step[0]*i+v.step[1]*j;
            }
            for(index_t l=0;l<t.nz;l++){
                emit(r[0],r[1],r[2]);
                for(int k=0;k<3;k++)r[k]+=t.form[k].step[2];
            }
        }
    }else{
        for(index_t i=0;i<t.nx;i++)for(index_t j=0;j<t.ny;j++)for(index_t k=0;k<t.nz;k++){
            index_t a[3]={i,j,k}, r[3];
            for(int h=0;h<3;h++){
                auto &p=t.plan[h];
                r[h]=p.outer(a[h],p.inner(a[(h+1)%3],a[(h+2)%3]));
            }
            emit(r[0],r[1],r[2]);
        }
    }
}

// A context maps local ranks to ranks in the array. Equal subbags
// require a non-affine map, tabulated when descending through that split.
struct Context {
    size64 origin=0,stride=1;
    const index_t *table=nullptr;
    index_t operator()(size64 r)const{
        size64 v=origin+stride*r;
        return table?table[v]:index_t(v);
    }
};

template<class Visit>
void below(const Range &r,Context ctx,Visit &visit){
    auto a=r.left,b=r.right;
    ctx.origin+=ctx.stride*r.begin;
    if(a==b){
        if(a->name.size()<3) return;
        vector<index_t> map(a->count);
        for(size64 j=0;j<a->count;j++){
            for(size64 i=0;i<a->count;i++){
                size64 h=max(i,j);
                map[i]=ctx(h*(h+1)/2+min(i,j));
            }
            visit(*a,{0,1,map.data()});
        }
    }else{
        if(a->name.size()>=3)
            for(size64 j=0;j<b->count;j++)
                visit(*a,{ctx.origin+j*ctx.stride,b->count*ctx.stride,ctx.table});
        if(b->name.size()>=3)
            for(size64 i=0;i<a->count;i++)
                visit(*b,{ctx.origin+i*b->count*ctx.stride,ctx.stride,ctx.table});
    }
}

template<class Emit>
struct Walk {
    Emit action;
    void operator()(Family &f,Context ctx){
        auto send=[&](index_t x,index_t y,index_t z){
            action(ctx(x),ctx(y),ctx(z));
        };
        if(!f.small.empty()){
            for(auto &v:f.small)send(v[0],v[1],v[2]);
            return;
        }
        for(auto &t:f.top) resolutions(t,send);
        for(auto &r:f.ranges) below(r,ctx,*this);
    }
};
void cache_small(){
    for(auto &[key,f]:catalog) if(key.size()>=3 && key.size()<=6){
        vector<array<index_t,3>> list;
        auto add=[&](index_t a,index_t b,index_t c){list.push_back({a,b,c});};
        Walk<decltype(add)>{add}(f,{});
        f.small.swap(list);
    }
}

byte_t *labels;
atomic<bool> invalid(false);
// Slot values are distance + 1. High bit = has a descending edge.
// In the parallel root pass overlapping writes always set the same bit.
template<bool shared> inline byte_t readslot(index_t i){
    if(shared)return __atomic_load_n(labels+i,__ATOMIC_RELAXED);
    return labels[i];
}
template<bool shared> inline void mark(index_t i,byte_t v,int low){
    if(v<128 && v>low){
        if(shared)__atomic_store_n(labels+i,byte_t(v|128),__ATOMIC_RELAXED);
        else labels[i]=v|128;
    }
}
byte_t current;
template<bool shared> inline void discover(index_t i,byte_t v){
    if(!v){
        if(shared)__atomic_store_n(labels+i,byte_t(current+1),__ATOMIC_RELAXED);
        else labels[i]=current+1;
    }
}
template<bool shared,bool propagate> inline void triangle(index_t i,index_t j,index_t k){
    auto a=readslot<shared>(i), b=readslot<shared>(j), c=readslot<shared>(k);
    if constexpr(propagate){
        if((a==current) | (b==current) | (c==current)){
            discover<shared>(i,a);discover<shared>(j,b);discover<shared>(k,c);
        }
        return;
    }
    int low=min({a&127,b&127,c&127}),high=max({a&127,b&127,c&127});
    if(high-low>1) invalid.store(true,memory_order_relaxed);
    mark<shared>(i,a,low);mark<shared>(j,b,low);mark<shared>(k,c,low);
}
template<bool propagate> void inspect(Family &f){
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t j=0;j<f.top.size();++j)
        resolutions(f.top[j],triangle<true,propagate>);
    // Disjoint rank intervals for the different root splits.
    auto jobs=f.ranges;
    sort(jobs.begin(),jobs.end(),[](Range x,Range y){
        return x.left->count*x.right->count>y.left->count*y.right->count;
    });
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t j=0;j<jobs.size();++j){
        Walk<decltype(&triangle<false,propagate>)> w{triangle<false,propagate>};
        below(jobs[j],{},w);
    }
}

struct Tree {Family *fam; index_t id;};
Tree parse(const string &s,size_t &i){
    char c=s.at(i++);
    if(c>='a' && c<='z')return {&catalog.at(string(1,c)),0};
    check(c=='(',"tree syntax");
    auto a=parse(s,i);
    check(s.at(i++)==',',"comma");
    auto b=parse(s,i);
    check(s.at(i++)==')',"close");
    return {&catalog.at(combine(a.fam->name,b.fam->name)),pair_rule(a.fam,b.fam)(a.id,b.id)};
}
index_t locate(string s,Family &f){
    size_t i=0;
    Tree t=parse(s,i);
    check(i==s.size() && t.fam==&f && t.id<f.count,"tree content");
    return t.id;
}
int main(int argc,char **argv)try{
    check(argc==2 || argc==3,"usage: verify summary [array or --pair]");
    bool pair_only=argc==3 && string(argv[2])=="--pair";
    double start=omp_get_wtime();
    ifstream in(argv[1]);
    string source,far,extra;
    int maximum;
    check(bool(in>>source>>far>>maximum) && maximum>0 && maximum<=100,"header");
    string all;
    for(char c:source)if(c>='a'&&c<='z')all+=c;
    check(all.size()==12,"expected twelve explicit leaves");
    sort(all.rbegin(),all.rend());
    prepare(all);
    Family &f=catalog.at(all);
    index_t root=locate(source,f),end=locate(far,f);
    vector<size64> bins(maximum+2);
    if(!pair_only)for(int i=1;i<=maximum+1;i++) check(bool(in>>bins[i]),"missing layer");
    check(!(in>>extra),"trailing fields");
    cache_small();
    if(argc==2 || pair_only){
        labels=new byte_t[f.count]();
        labels[root]=1;
        for(current=1;current<=maximum;current++){
            inspect<true>(f);
            cout<<"Pass "<<int(current)<<"  "<<omp_get_wtime()-start<<"s"<<endl;
        }
    }else{
        ifstream file(argv[2],ios::binary);
        labels=new byte_t[f.count];
        check(bool(file.read(reinterpret_cast<char*>(labels),f.count)) &&
              file.peek()==EOF && !file.bad(),"wrong array length");
    }
    check(labels[root]==1 && labels[end]==maximum+1,"endpoint mismatch");
    if(pair_only){
        for(size64 i=0;i<f.count;i++){
            check(labels[i]>0 && labels[i]<=maximum+1,"missing distance");
            bins[labels[i]]++;
        }
        cout<<"Layers";
        for(int i=1;i<=maximum+1;i++) cout<<" "<<bins[i];
        cout<<endl;
    }
    check(bins[1]==1,"source multiplicity");
    for(size64 i=0;i<f.count;i++){
        int d=labels[i];
        if(d==0 || d>maximum+1 || !bins[d])fail("label outside census");
        --bins[d];
    }
    for(auto v:bins)check(!v,"wrong census");
    cout<<"Read "<<f.count<<" labels in "<<omp_get_wtime()-start<<"s"<<endl;
    inspect<false>(f);
    check(!invalid.load(),"edge difference exceeds one");
    for(size64 i=0;i<f.count;i++)
        if(i!=root && labels[i]<128) fail("no descending edge");
    delete[] labels;
    cout<<"ACCEPT  "<<source<<"  max "<<maximum<<"  time "<<omp_get_wtime()-start<<"s"<<endl;
}catch(const exception &e){
    cerr<<"REJECT: "<<e.what()<<endl;
    return 1;
}
