// Construct tables of rules by intersection and simultaneous trie traversal.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Triple=array<int,3>;
vector<Triple> triples;
int floor6;
using Bits=bitset<720>;
Bits allow[20][6];
vector<string> out;
map<string,int> scores;
string word(20,'?');

int place(int x,int y,int z){return (x>y)+(x>z);}
void init6(){
    // p maps alternatives to positions.
    array<int,6> p{0,1,2,3,4,5}; int h=0;
    do{
        for(int t=0;t<20;t++){
            auto [a,b,c]=triples[t];
            int rank[]={place(p[a],p[b],p[c]),place(p[b],p[c],p[a]),place(p[c],p[a],p[b])};
            int r=0;
            for(int x=0;x<3;x++) for(int y=0;y<3;y++) if(x!=y)
                allow[t][r++][h]=rank[x]!=y;
        }
        h++;
    }while(next_permutation(p.begin(),p.end()));
}
void six(int free,Bits alive){
    if(!free){out.push_back(word);scores[word]=alive.count();return;}
    int cost=100000,t=-1;
    for(int u=free;u;u&=u-1){
        int i=__builtin_ctz(u),s=0;
        for(auto &m:allow[i]) s+=max(0,(int)(alive&m).count()+1-floor6);
        if(s<cost){cost=s;t=i;}
    }
    if(!cost)return;
    for(int r=0;r<6;r++){
        auto next=alive&allow[t][r];
        if(next.count()>=unsigned(floor6)){
            word[t]=char('0'+r);
            six(free^(1<<t),next);
        }
    }
}
struct Node {int child[6]{};};
vector<Node> trie;
using State=array<int,9>;
vector<pair<int,int>> pairs;
int m;
void extend(int d,State state){
    if(d==int(pairs.size())){out.push_back(word);return;}
    auto [a,b]=pairs[d];
    for(int r=0;r<6;r++){
        State next=state;bool ok=true;
        for(int i=0;i<m;i++) if(i!=a && i!=b){
            next[i]=trie[state[i]].child[r];
            if(!next[i]){ok=false;break;}
        }
        if(ok){
            word+=char('0'+r);
            extend(d+1,next);
            word.pop_back();
        }
    }
}
void grow(const vector<string>& prev,int n){
    m=n-1;
    int prefix=(m-1)*(m-2)*(m-3)/6;
    map<string,int> root;
    trie.assign(1,Node());
    for(auto &w:prev){
        int &top=root[w.substr(0,prefix)];
        if(!top){top=trie.size();trie.emplace_back();}
        int at=top;
        for(size_t i=prefix;i<w.size();i++){
            int r=w[i]-'0';
            if(!trie[at].child[r]){
                trie[at].child[r]=trie.size();trie.emplace_back();
            }
            at=trie[at].child[r];
        }
    }
    pairs.clear();
    for(int j=1;j<m;j++)for(int i=0;i<j;i++)pairs.emplace_back(i,j);
    for(auto &w:prev){
        State state{};
        for(int i=0;i<m;i++){
            string core;
            for(size_t t=0;t<w.size();t++){
                auto [a,b,c]=triples[t];
                if(i!=a && i!=b && i!=c)core+=w[t];
            }
            auto pos=root.find(core);
            if(pos==root.end())break;
            state[i]=pos->second;
        }
        if(state[m-1]){
            word=w;
            extend(0,state);
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    floor6=stoi(argv[1]);
    for(int c=2;c<9;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++) triples.push_back({a,b,c});
    init6();
    six((1<<20)-1,Bits().set());
    for(int n=6;n<=9;n++){
        sort(out.begin(),out.end());
        cerr<<floor6<<" on "<<n<<": "<<out.size()<<" ("<<double(clock())/CLOCKS_PER_SEC<<" s)\n";
        ofstream f(string(argv[2])+"/"+to_string(floor6)+"-"+to_string(n)+".txt");
        f.exceptions(ios::failbit|ios::badbit);
        for(auto &w:out){f<<w;if(n==6)f<<" "<<scores.at(w);f<<'\n';}
        f.close();
        if(n==9||out.empty())break;
        vector<string> prev;
        out.swap(prev);
        grow(prev,n+1);
    }
}
