// Larger endpoint calculation, Section 16. The input comes from
// check_edge.py after deriving all exclusions in ordinary --band mode.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <array>
#include <vector>
using namespace std;

void require(bool ok, const string& reason){
    if(!ok){cerr<<"Rejected offset calculation: "<<reason<<'\n';exit(1);}
}

struct Option{int period, residue;};

// Index the congruences on t by D mod 5h. For each D, the phase
// mu is forced by D mod 5. The doubling index is mu + 4t.
struct Table{
    int modulus;
    vector<vector<Option>> options;
    vector<bool> seen;
    explicit Table(int h):modulus(5*h),options(modulus),seen(modulus){}
    void add(int b,bool family){
        int x=((28-5*b)%modulus+modulus)%modulus;
        int y=x, length=0;
        do{y=2*y%modulus;++length;}while(y!=x);
        require(length%4==0,"doubling period");
        int p=length/4;
        for(int j=0;j<length;++j){
            seen[y]=true;
            if(family)options[y].push_back({p,j/4});
            else for(int r=0;r<p;++r)if(r!=j/4)options[y].push_back({p,r});
            y=2*y%modulus;
        }
    }
};

struct Row{
    bool family;
    vector<Table> tables;
    vector<Option> clause;
    explicit Row(const string& line){
        istringstream in(line);
        require(bool(in>>family),"row type");
        int h,b;
        while(in>>h){
            require(bool(in>>b)&&3<=h&&h<=2047&&h%2&&0<=b&&b<h,"residue");
            require(family||(tables.empty()&&b==0),"factor row");
            if(tables.empty()||tables.back().modulus!=5*h)tables.emplace_back(h);
            tables.back().add(b,family);
        }
        require(in.eof()&&(family||tables.size()==1),"row format");
    }
    // Return false for a clause already satisfied by every t.
    bool needed(int d){
        clause.clear();
        for(const Table& table:tables){
            int x=d%table.modulus;
            if(!family&&!table.seen[x])return false;
            for(auto option:table.options[x]){
                if(option.period==1)return false;
                clause.push_back(option);
            }
        }
        return true;
    }
};

thread_local vector<Row> rows;
thread_local vector<Option> path;

// Each row still to be met needs one option consistent with the
// previously selected options. Only a negative answer is used.
bool compatible(const vector<int>& remaining){
    int chosen=-1;
    vector<int> pending;
    vector<Option> best, current;
    for(int i:remaining){
        bool satisfied=false;
        current.clear();
        for(auto [p,r]:rows[i].clause){
            bool ok=true;
            for(auto [m,t]:path){
                if((r-t)%gcd(m,p)){ok=false;break;}
                if(m%p==0){satisfied=true;break;}
            }
            if(satisfied)break;
            if(ok)current.push_back({p,r});
            // No need to finish a clause that cannot replace the
            // shortest. It stays pending for the next level.
            if(chosen>=0&&current.size()>=best.size())break;
        }
        if(satisfied)continue;
        if(current.empty())return false;
        pending.push_back(i);
        if(chosen<0||current.size()<best.size()){
            best=current;
            chosen=i;
        }
    }
    if(chosen<0)return true;
    pending.erase(find(pending.begin(),pending.end(),chosen));
    for(auto option:best){
        path.push_back(option);
        bool ok=compatible(pending);
        path.pop_back();
        if(ok)return true;
    }
    return false;
}

bool covered(int d){
    vector<int> remaining;
    for(int i=0;i<int(rows.size());++i)if(rows[i].needed(d)){
        if(rows[i].clause.empty())return true;
        remaining.push_back(i);
    }
    return !compatible(remaining);
}

int main(){
    vector<string> lines;
    string line;
    while(getline(cin,line))lines.push_back(line);
    constexpr int limit=41943040, workers=2;
    array<int,workers> counts{},missing{};
    auto run=[&](int worker){
        for(const auto& input:lines)rows.emplace_back(input);
        for(int d=1+2*worker;d<limit;d+=2*workers)if(d%5){
            if(!covered(d)){missing[worker]=d;return;}
            ++counts[worker];
        }
    };
    array<thread,workers> tasks;
    for(int w=0;w<workers;++w)tasks[w]=thread(run,w);
    for(auto& task:tasks)task.join();
    int first=limit;
    for(int d:missing)if(d)first=min(first,d);
    if(first<limit)require(false,"uncovered endpoint offset "+to_string(first));
    int count=accumulate(counts.begin(),counts.end(),0);
    require(count==16777216,"offset count");
    cout<<"Verified "<<count<<" endpoint offsets using "<<lines.size()<<" rows\n";
}
