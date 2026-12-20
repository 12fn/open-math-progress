// Independent signed check for the three maximality certificates. C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Grid = array<int,100>;
using Trace = array<int,20>;
using Word = uint64_t;

void require(bool ok,const char* why) {
    if(!ok) throw runtime_error(why);
}
template<size_t N> int dot(const array<int,N>& x,const array<int,N>& y) {
    return inner_product(x.begin(),x.end(),y.begin(),0);
}
int diagonal(int i,int j) {
    return 10*(i/5)+5*(j/5)+(10+j-i)%5;
}
Trace trace(const Grid& x) {
    Trace t{};
    for(int i=0;i<10;i++) for(int j=0;j<10;j++) t[diagonal(i,j)]+=x[10*i+j];
    return t;
}
void check_trace(const Trace &v) {
    int a=0,b=0,c=0;
    for(int i=0;i<20;i++) {
        (i<10?a:b)+=v[i];
        if(i%10<5)c+=v[i];
    }
    require(!a && !b && !c && dot(v,v)>0,"invalid trace");
}

set<Grid> read_family(const char *file,int k) {
    ifstream f(file,ios::binary);
    require(f.good(),"input");
    set<Grid> family;
    for(int h=0;h<k;h++) {
        Grid a;
        for(int &z:a) {
            int c=f.get();
            require(c=='0'||c=='1',"not binary");
            z=c=='0'?1:-1;
        }
        require(f.get()=='\n',"missing LF");
        for(int j=0;j<10;j++) {
            int r=0,c=0;
            for(int i=0;i<10;i++) r+=a[10*j+i],c+=a[10*i+j];
            require(!r && !c,"unbalanced");
        }
        for(const Grid &b:family)require(!dot(a,b),"not orthogonal");
        family.insert(a);
    }
    require(f.get()==EOF && !f.bad(),"trailing data or read error");
    for(const Grid &a:family) {
        Grid moved;
        for(int i=0;i<10;i++) for(int j=0;j<10;j++) {
            int p=i%5==4?i-4:i+1, q=j%5==4?j-4:j+1;
            moved[10*p+q]=a[10*i+j];
        }
        require(family.count(moved),"not closed");
    }
    return family;
}

// Compress the necessary row-sum and inner-product equations to one
// equation in Z/(2^64). Collisions can only cause rejection.
array<Word,100> weights(const set<Grid> &family) {
    Word x=1;
    auto next = [&]() {
        x^=x<<13; x^=x>>7; x^=x<<17;
        return x;
    };
    array<Word,100> a;
    for(int i=0;i<10;i++) fill_n(a.begin()+10*i,10,next());
    for(const Grid &s:family) {
        Word w=next();
        for(int i=0;i<100;i++) a[i]+=w*s[i];
    }
    return a;
}

// Enumerate the signs on each five-column strip by allocating + signs
// diagonal by diagonal. Each new diagonal meets every column once.
struct Strip {
    struct Option { array<int,5> inc; Word value; };
    array<vector<Option>,10> choices;
    vector<Word> sums;
    void visit(int t,array<int,5> counts,Word value) {
        if(t==10) {
            sums.push_back(value);
            return;
        }
        for(const Option &o:choices[t]) {
            array<int,5> c{};
            bool ok=true;
            for(int j=0;j<5;j++) {
                c[j]=counts[j]+o.inc[j];
                if(c[j]>5 || c[j]+9-t<5) {ok=false;break;}
            }
            if(ok) visit(t+1,c,value+o.value);
        }
    }
    Strip(const Trace &z,int strip,const array<Word,100> &a) {
        int next=0;
        for(int d=0;d<20;d++) if(d/5%2==strip) {
            for(int b=0;b<32;b++) {
                Option o{};
                int s=0;
                for(int j=0;j<5;j++) {
                    int col=5*strip+j;
                    int i=5*(d/10)+(j+5-d%5)%5;
                    require(diagonal(i,col)==d,"index");
                    o.inc[j]=b>>j&1;
                    int sign=2*o.inc[j]-1;
                    s+=sign;
                    o.value+=a[10*i+col]*sign;
                }
                if(s==z[d]) choices[next].push_back(o);
            }
            next++;
        }
        visit(0,{},0);
        if(strip)for(Word &v:sums) v=-v;
        sort(sums.begin(),sums.end());
    }
};
void exclude(const Trace &z,const array<Word,100> &a) {
    Strip left(z,0,a),right(z,1,a);
    size_t i=0,j=0;
    while(i<left.sums.size() && j<right.sums.size()) {
        Word u=left.sums[i],v=right.sums[j];
        require(u!=v,"possible mate or compression collision");
        if(u<v) i++; else j++;
    }
    cout<<"disjoint strip lists "<<left.sums.size()<<" "<<right.sums.size()<<"\n";
}

int main(int argc,char **argv) try {
    require(argc==3,"check_max file k");
    int k=stoi(argv[2]);
    require(k==33 || k==36 || k==39,"unsupported k");
    auto family=read_family(argv[1],k);
    set<Trace> basis;
    for(auto &s:family)basis.insert(trace(s));
    // Each vector below contains a unit, so any mate whose trace is a
    // multiple of it has an odd integer coefficient. A 3 forces +/-1.
    // For k=39 apply the same reasoning to the sum and difference
    // of the coefficients at coordinates (9,0) and (1,2).
    vector<Trace> extra;
    if(k==36)extra.push_back({3,-3,3,-1,-3, 1,-1,1,-3,3, 1,-1,1,-3,3, -1,-1,1,-3,3});
    if(k==39) {
        extra.push_back({3,1,3,-3,-1, -1,1,-3,1,-1, 1,-1,1,-1,-3, -3,3,3,3,-3});
        extra.push_back({3,-1,-3,3,1, 1,-3,-1,1,-1, -1,-1,1,-3,1, -3,-3,3,3,3});
    }
    for(const auto &v:extra)require(basis.insert(v).second,"duplicate direction");
    require(basis.size()==17,"dimension");
    for(auto &u:basis) {
        check_trace(u);
        for(auto &v:basis)if(u!=v)require(!dot(u,v),"directions");
    }
    auto w=weights(family);
    for(const auto &v:extra)exclude(v,w);
    cout<<"PASS maximal "<<k<<"-MOFS(10)\n";
    return 0;
} catch(const exception &e) {
    cerr<<e.what()<<"\n";
    return 1;
}
