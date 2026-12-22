// Independent bottom-up verification. Use V directly and piles as bytes.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

unordered_map<string,int> known;
string canonical(string s){
    sort(s.begin(),s.end(),greater<char>());
    while(!s.empty() && !s.back()) s.pop_back();
    return s;
}
int nim(const string &s){return accumulate(s.begin(),s.end(),0,bit_xor<int>());}
int eval(const string &s){
    if(nim(s)==0) return known.at(canonical(s));
    // The winner minimizes V, losing one unit of V per candy taken.
    int low=10000;
    for(size_t i=0;i<s.size();++i){
        string t=s;
        t[i]=0;
        int y=nim(t); // XOR of the untouched piles
        if(y<s[i]){
            t[i]=y;
            low=min(low,known.at(canonical(t))-(s[i]-y));
        }
    }
    assert(low<10000);
    return low;
}
void verify_table(){
    ifstream f("positions.txt");
    string row;
    int prev=-1;
    while(getline(f,row)){
        istringstream r(row);
        int total,w,x;
        assert(r>>total>>w);
        string s;
        while(r>>x){ assert(x>=1 && x<=63); s+=char(x); }
        assert(r.eof() && s==canonical(s) && !nim(s));
        assert(prev<=total && total==accumulate(s.begin(),s.end(),0));
        prev=total;
        int high=s.empty()?0:-10000;
        // At P the loser maximizes V and adds the candies removed.
        for(size_t i=0;i<s.size();i++){
            string t=s;
            for(t[i]=0;t[i]<s[i];++t[i])
                high=max(high,s[i]-t[i]+eval(t));
        }
        assert(high==total-2*w && !known.count(s));
        known[s]=high;
    }
    cout<<"verified P rows "<<known.size()<<'\n';
}
// Distribute bits one by one among existing blocks or one fresh block.
void partitions(int a,string blocks,vector<string>& cuts){
    if(!a){
        if(blocks.size()>=2){
            sort(blocks.begin(),blocks.end());
            cuts.push_back(blocks);
        }
        return;
    }
    int bit=a&-a;
    partitions(a-bit,blocks+char(bit),cuts);
    for(char &b:blocks){
        b+=bit;
        partitions(a-bit,blocks,cuts);
        b-=bit;
    }
}
int main(){
    verify_table();
    ifstream data("games.csv");
    string line;
    assert(getline(data,line) && line=="a,b,c,xor,V,splits,bestV,bestSplit,worse,equal,better");
    int count=0,tests=0;
    for(int a=0;a<=61;a++){
        vector<string> cuts;
        partitions(a,"",cuts);
        sort(cuts.begin(),cuts.end());
        assert(adjacent_find(cuts.begin(),cuts.end())==cuts.end());
        for(int b=a+1;b<=62;b++) for(int c=b+1;c<=63;c++){
            string bc{char(b),char(c)};
            int v=eval(bc+char(a)),best=-10000,lt=0,eq=0,gt=0;
            vector<string> choices;
            for(const string &p:cuts){
                int score=eval(bc+p);
                if(score>best){best=score;choices.clear();}
                if(score==best){
                    string show;
                    for(char x:p){ if(!show.empty()) show+='+'; show+=to_string(x); }
                    choices.push_back(show);
                }
                lt+=score<v;eq+=score==v;gt+=score>v;
                ++tests;
            }
            if(cuts.empty()) choices.push_back("");
            assert(getline(data,line));
            bool ok=false;
            for(const string &choice:choices){
                ostringstream r;
                r<<a<<','<<b<<','<<c<<','<<(a^b^c)<<','<<v<<','<<cuts.size()<<',';
                if(!cuts.empty()) r<<best;
                r<<','<<choice<<','<<lt<<','<<eq<<','<<gt;
                if(line==r.str()){ok=true;break;}
            }
            assert(ok);
            count++;
        }
    }
    assert(!getline(data,line));
    cout<<"verified games "<<count<<", splits "<<tests<<'\n';
    assert(eval(string{1,2,4,8,16,42,53})==94);
}
