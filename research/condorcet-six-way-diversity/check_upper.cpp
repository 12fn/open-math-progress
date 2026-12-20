// Standalone replay for the impossibility certificates. C++17.
// Triple names and six-sets are bit masks throughout. No search headers or data files
// apart from the two certificates.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
void check(bool ok, string why) { if (!ok) throw runtime_error(why); }
vector<int> subsets(int n,int size){
    vector<int> v;
    for(int a=0;a<(1<<n);++a)
        if(bitset<9>(a).count()==size_t(size)) v.push_back(a);
    return v;
}
vector<string> orders(int n){
    if(n==0)return {""};
    vector<string> v;
    for(string s:orders(n-1))
        for(int i=0;i<n;++i) v.push_back(s.substr(0,i)+char('a'+n-1)+s.substr(i));
    return v;
}
using Mask=bitset<720>;
Mask banned[20][6];
void init(){
    // Local labels a < b < c, word read from best to worst.
    // The six bans say a not 2nd, a not 3rd, b not 1st, b not 3rd,
    // c not 1st, c not 2nd.
    const string bad[6][2]={{"bac","cab"},{"bca","cba"},{"bac","bca"},
                            {"acb","cab"},{"cab","cba"},{"acb","bca"}};
    const auto full=orders(6);
    check(full.size()==720,"order generation");
    int i=0;
    for(int triple:subsets(6,3)){
        string names;
        for(int j=0;j<6;++j) if(triple&(1<<j))names+=char('a'+j);
        for(int k=0;k<720;++k){
            string local;
            for(char x:full[k]){
                auto j=names.find(x);
                if(j!=string::npos)local+=char('a'+j);
            }
            for(int r=0;r<6;++r)
                if(local==bad[r][0]||local==bad[r][1])banned[i][r].set(k);
        }
        ++i;
    }
    check(i==20,"triple generation");
}
map<string,int> table;
void build(string& w,const Mask& live){
    int best=721,index=-1;
    for(int i=19;i>=0;--i)if(w[i]=='-'){
        int worst=0;
        for(const auto& reject:banned[i]){
            worst=max(worst,int((live & ~reject).count()));
            if(worst>=best)break;
        }
        if(worst<best){best=worst;index=i;}
    }
    if(index<0){
        check(table.emplace(w,live.count()).second,"repeated word");
        return;
    }
    if(best<39)return;
    for(int r=0;r<6;++r){
        Mask child=live & ~banned[index][r];
        if(child.count()<39)continue;
        w[index]=char('0'+r);
        build(w,child);
        w[index]='-';
    }
}

// Each six-set has one current prefix state. The root has index 1.
// State 0 denotes a missing prefix. A score appears only at depth 20.
struct Vertex {int step[6]{};int score=0;};
vector<Vertex> machine(2);
void insert(const string& s,int score){
    int k=1;
    for(char c:s){
        int d=c-'0';
        if(!machine[k].step[d]){
            machine[k].step[d]=int(machine.size());
            machine.emplace_back();
        }
        k=machine[k].step[d];
    }
    machine[k].score=score;
}
struct Product {
    // affected[t] lists the indices of six-sets containing triple number t.
    vector<vector<int>> affected;
    vector<int> current;
    array<unsigned long long,721> exact{};
    explicit Product(int n){
        auto six=subsets(n,6);
        current.assign(six.size(),1);
        for(int t:subsets(n,3)){
            affected.emplace_back();
            for(size_t i=0;i<six.size();++i)
                if((six[i]&t)==t) affected.back().push_back(int(i));
        }
    }
    void visit(size_t depth){
        if(depth==affected.size()){
            int score=720;
            for(int q:current)score=min(score,machine[q].score);
            if(score<39)throw runtime_error("incomplete state");
            if(exact[score]==numeric_limits<unsigned long long>::max())throw overflow_error("score count");
            ++exact[score];
            return;
        }
        auto& indices=affected[depth];
        int saved[84]; // at most C(9,6) six-sets
        size_t len=indices.size();
        for(size_t j=0;j<len;++j)saved[j]=current[indices[j]];
        for(int d=0;d<6;++d){
            size_t j=0;
            for(;j<len;++j){
                int to=machine[saved[j]].step[d];
                if(!to)break;
                current[indices[j]]=to;
            }
            // Only on success are all affected entries needed.
            if(j==len)visit(depth+1);
        }
        for(size_t j=0;j<len;++j)current[indices[j]]=saved[j];
    }
};
void verify_file(const string& name,const string& expected){
    ifstream f(name,ios::binary);
    check(f.good(),"cannot open "+name);
    string s((istreambuf_iterator<char>(f)),istreambuf_iterator<char>());
    check(!f.bad()&&s==expected,"certificate mismatch in "+name);
}
}
int main(int argc,char **argv)try{
    check(argc==2,"usage: check_upper CERT_DIRECTORY");
    string dir=string(argv[1])+"/";
    init();
    string w(20,'-');
    Mask all; all.set();
    build(w,all);
    ostringstream rows;
    for(auto& [s,score]:table){
        rows<<s<<" "<<score<<"\n";
        insert(s,score);
    }
    verify_file(dir+"six.txt",rows.str());
    cout<<"verified six-point table ("<<table.size()<<" rows)"<<endl;
    ostringstream counts;
    for(int n=6;n<=9;++n){
        Product p(n); p.visit(0);
        unsigned long long total=0;
        const int upper[]={45,42,41,39};
        for(int k=720;k>=39;--k){
            if(k>upper[n-6])check(!p.exact[k],"found a counterexample to upper bound");
            check(total<=numeric_limits<unsigned long long>::max()-p.exact[k],"cumulative overflow");
            total+=p.exact[k];
            if(k<=45)counts<<n<<" "<<k<<" "<<total<<"\n";
        }
        cout<<n<<" points: "<<total<<" local systems with minimum >= 39"<<endl;
    }
    verify_file(dir+"counts.txt",counts.str());
    cout<<"PASS upper bounds"<<endl;
    return 0;
}catch(const std::exception& e){
    std::cerr<<"REJECT "<<e.what()<<"\n";
    return 1;
}
