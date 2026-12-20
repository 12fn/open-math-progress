// Check one explicit relabelling or seven-name obstruction per system.
// Uses ordinary lexicographic permutations, with no orbit search.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
const string names = "0123456789";
void require(bool ok, const string& reason) {
    if (!ok) throw runtime_error(reason);
}

struct Ban {int x,y,z,pos;}; // x cannot be at pos among x,y,z
using Rules = vector<Ban>;

Rules decode(const string& w) {
    require(w.size()==120 && w.find_first_not_of("012345")==string::npos,
            "invalid rule word");
    Rules f;
    for (int c=2; c<10; ++c)
        for (int b=1; b<c; ++b)
            for (int a=0; a<b; ++a) {
                Ban options[] = {{a,b,c,2},{a,b,c,3},{b,a,c,1},
                                 {b,a,c,3},{c,a,b,1},{c,a,b,2}};
                f.push_back(options[w[f.size()]-'0']);
            }
    return f;
}

// Enumerate every ranking on 'ground' that satisfies its internal rules.
template<class Action>
void each(const Rules& f, string ground, Action action) {
    sort(ground.begin(),ground.end());
    bool present[10]{};
    for (char x:ground) {
        require('0'<=x && x<='9' && !present[x-'0'],"invalid names");
        present[x-'0']=true;
    }
    Rules local;
    for (auto r:f)
        if (present[r.x] && present[r.y] && present[r.z]) local.push_back(r);
    do {
        int rank[10]{};
        for (int i=0; i<int(ground.size()); ++i) rank[ground[i]-'0']=i;
        bool ok=true;
        for (auto r:local) {
            if (1+(rank[r.y]<rank[r.x])+(rank[r.z]<rank[r.x])==r.pos) {
                ok=false;
                break;
            }
        }
        if (ok) action(ground);
    } while (next_permutation(ground.begin(),ground.end()));
}

int mask(int a,int b,int c) {return (1<<a)|(1<<b)|(1<<c);}

void image(const Rules& f, const Rules& champion, string p) {
    // p maps the labels in this row back to the labels of the champion.
    require(is_permutation(p.begin(),p.end(),names.begin(),names.end()),"bad bijection");
    array<pair<int,int>,1024> table{};
    for (auto r:champion) table[mask(r.x,r.y,r.z)]={r.x,r.pos};
    for (auto r:f) {
        int x=p[r.x]-'0', y=p[r.y]-'0', z=p[r.z]-'0';
        require(table[mask(x,y,z)]==make_pair(x,r.pos),"bad rule image");
    }
}

void obstruction(const Rules& f, const string& seven) {
    require(seven.size()==7,"wrong obstruction length");
    set<string> views;
    each(f,seven,[&](string u) {
        u.erase(u.find(seven.back()),1);
        views.insert(u);
    });
    require(views.size()==38,"expected exactly 38 restrictions");
}

void end_file(ifstream& stream) {
    require(stream.peek()==EOF && !stream.bad(),"extra data or read error");
}
}

int main(int argc,char** argv) try {
    require(argc==2,"usage: verify CERT_DIRECTORY");
    string dir=string(argv[1])+"/";
    ifstream rule(dir+"rules.txt"), orders(dir+"orders.txt");
    ifstream systems(dir+"systems.txt"), extensions(dir+"extensions.txt");
    require(rule && orders && systems && extensions,"missing certificate file");
    string w,line;
    require(bool(getline(rule,w)),"missing champion");
    end_file(rule);
    Rules champion=decode(w);
    int count[4]{};
    for (auto r:champion) ++count[r.pos];
    require(count[1]==60 && count[3]==60,"unbalanced champion");
    int size=0;
    each(champion,names,[&](const string& u) {
        require(getline(orders,line) && line==u,"wrong full domain");
        ++size;
    });
    end_file(orders);
    require(size==1100,"unexpected order count");

    int yes=0,no=0;
    while (getline(systems,w)) {
        Rules f=decode(w);
        require(getline(extensions,line) && !line.empty(),"missing certificate row");
        if (line[0]=='+') {
            image(f,champion,line.substr(1));
            ++yes;
        } else {
            require(line[0]=='-',"bad certificate tag");
            obstruction(f,line.substr(1));
            ++no;
        }
    }
    require(systems.eof() && !systems.bad(),"system read error");
    end_file(extensions);
    require(yes==1100 && no==12604,"wrong witness counts");
    cout << "PASS full domain (" << size << "), " << yes
         << " relabellings, " << no << " seven-name obstructions\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "REJECT " << e.what() << '\n';
    return 1;
}
