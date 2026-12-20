// Standalone proof reader, C++17. Accepts exactly one refutation and
// one list of five questions. No reliance on the search or its score tables.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void require(bool b, const char *msg) { if (!b) throw runtime_error(msg); }

using Column = array<int,4>;  // most significant trit first
Column expand(int x) {
    return {x/27, x/9%3, x/3%3, x%3};
}
struct Reader {
    ifstream file;
    unsigned long long pos=0;
    vector<Column> p;
    unsigned long long splits[8]{}, sym[8]{}, pairs[8]{};
    explicit Reader(const char *path) : file(path, ios::binary) {}
    unsigned readWord(){
        unsigned char b[4];
        require(bool(file.read(reinterpret_cast<char*>(b),4)), "short certificate");
        ++pos;
        unsigned u=0;
        for(int i=3;i>=0;--i)u=u*256+b[i];
        return u;
    }
    void collision(unsigned w){
        // Reverse of the prefix order. Digit zero puts 0 on both sides.
        const string L="0001122", R="0120201";
        string s,t;
        for(size_t i=0;i<p.size();++i){
            size_t k=w%8; w/=8;
            require(k<L.size(),"invalid pair digit");
            s=L[k]+s; t=R[k]+t;
        }
        require(w==0 && s!=t,"invalid pair length or identity");
        for(int j=0;j<4;++j){
            int a=0,b=0;
            for(size_t i=0;i<p.size();++i){
                a+=(s[i]-'0'==p[i][j]);
                b+=(t[i]-'0'==p[i][j]);
            }
            require(a==b,"different black counts");
        }
        sort(s.begin(),s.end()); sort(t.begin(),t.end());
        require(s==t,"different compositions");
    }
    void symmetry(unsigned u){
        array<int,4> rows;
        array<int,3> colours;
        for(int& i:rows){i=u%4; u/=4;}
        for(int& i:colours){i=u%4; u/=4;}
        require(!u && is_permutation(rows.begin(),rows.end(),array<int,4>{0,1,2,3}.begin())
                   && is_permutation(colours.begin(),colours.end(),array<int,3>{0,1,2}.begin()),
                   "invalid transformation");
        vector<Column> q;
        for(auto c:p){
            Column d;
            for(int j=0;j<4;++j)d[3-j]=colours[c[3-rows[j]]];
            q.push_back(d);
        }
        sort(q.rbegin(),q.rend());
        require(q>p,"transformed prefix fails to increase");
    }
    void tree(int bound){
        const auto before=pos;
        const unsigned word=readWord();
        const size_t d=p.size();
        if(word%8){
            collision(word);
            ++pairs[d];
        } else if(word%16){
            symmetry(word/16);
            ++sym[d];
        } else {
            require(d<7,"unresolved complete matrix");
            ++splits[d];
            for(int c=bound;c>0;){
                p.push_back(expand(--c));
                tree(c);
                p.pop_back();
            }
            require(word/16==pos-before,"wrong subtree size");
        }
    }
    void verify(){
        tree(81);
        require(file.peek()==EOF && file.eof() && !file.bad(),"trailing data or read error");
        cout<<"depth   split   symmetry   collision\n";
        for(int i=0;i<8;i++)cout<<i<<"  "<<splits[i]<<"  "<<sym[i]<<"  "<<pairs[i]<<'\n';
        cout<<pos<<" nodes verified\n";
    }
};

pair<int,int> reply(const string& q, const string& s){
    int black=0,white=0;
    string bag;
    for(unsigned i=0;i<7;++i)
        if(q[i]==s[i])++black;
        else bag+=s[i];
    for(unsigned i=0;i<7;++i)if(q[i]!=s[i]){
        auto j=bag.find(q[i]);
        if(j!=string::npos){ bag.erase(j,1); ++white; }
    }
    return {black,white};
}
void upper(const char *path){
    ifstream in(path);
    array<string,5> qs;
    for(auto& q:qs)
        require(bool(in>>q) && q.size()==7 && q.find_first_not_of("123")==string::npos,"invalid question");
    string extra;
    require(!(in>>extra) && in.eof() && !in.bad(),"unexpected question data");
    set<array<pair<int,int>,5>> results;
    for(int n=0;n<2187;++n){
        int x=n;
        string s;
        for(int j=0;j<7;++j){ s+=char('1'+x%3); x/=3; }
        array<pair<int,int>,5> answers;
        transform(qs.begin(),qs.end(),answers.begin(),[&](const string& q){return reply(q,s);});
        require(results.insert(answers).second,"five rows have a collision");
    }
    cout<<results.size()<<" distinct black/white transcripts\n";
}
int main(int argc, char**argv){
    try{
        require(argc==3,"usage: check four.bin five.txt");
        Reader reader(argv[1]);
        reader.verify();
        upper(argv[2]);
    }catch(const exception& e){
        cerr<<"REJECT: "<<e.what()<<'\n';
        return 1;
    }
    cout<<"ACCEPT\n";
}
