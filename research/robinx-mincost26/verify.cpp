// A second audit from the pinned RobinX files. Standard C++17.
// Format-specific scanner for the bundled XML, not a general XML parser.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Integer = int64_t;
constexpr int N=26, R=25, P=325;
using Domains = array<uint32_t,P>;
using GameCosts = array<array<Integer,R>,P>;
int price[N][N][R];
int indexOf[N][N];
GameCosts base;
struct Cut {int round; vector<int> edges; int limit;};
vector<Cut> cuts;
int leaves=0, target;
Integer minimumValue=INT64_MAX;
void must(bool ok, string why) {
    if (!ok) throw runtime_error(why);
}
int field(const string &s, const string &name) {
    string start=" "+name+"=\"";
    size_t begin=s.find(start);
    must(begin!=string::npos,"attribute missing");
    begin+=start.size();
    auto last=s.find('"',begin);
    string num=s.substr(begin,last-begin);
    int v=stoi(num);
    must(to_string(v)==num,"attribute syntax");
    return v;
}
void readData(){
    ifstream f("data/MinCost26.xml");
    string line;
    for(auto &matrix:price)for(auto &a:matrix)fill(begin(a),end(a),-1);
    int count=0;
    while(getline(f,line))if(line.find("<cost ")!=string::npos) {
        int i=field(line,"team1"),j=field(line,"team2"),r=field(line,"slot"),c=field(line,"cost");
        must(0<=i&&i<N&&0<=j&&j<N&&0<=r&&r<R&&0<=c&&c<=1000,"price domain");
        must(price[i][j][r]==-1,"duplicate cost");
        price[i][j][r]=c;
        count++;
    }
    must(count==N*N*R,"incomplete prices");
    for(int i=0,e=0;i<N;i++)for(int j=i+1;j<N;j++,e++){
        indexOf[i][j]=indexOf[j][i]=e;
        for(int r=0;r<R;r++)base[e][r]=10000LL*min(price[i][j][r],price[j][i][r]);
    }
    // Decode each cut to the list of unordered pairs internal to its team set.
    ifstream support("cert/lower.txt");
    for(int i=0;i<27;i++)getline(support,line);
    while(getline(support,line)){
        istringstream in(line);
        int t;
        in>>t;
        vector<int> members;
        Cut cut{-1,{},0};
        while(in>>t){
            must(P<=t&&t<P+N*R,"cut index");
            int r=(t-P)/N;
            if(cut.round==-1)cut.round=r;
            must(cut.round==r,"mixed rounds");
            int i=(t-P)%N;
            for(int j:members){
                must(i!=j,"duplicate team");
                cut.edges.push_back(indexOf[i][j]);
            }
            members.push_back(i);
        }
        must(members.size()%2==1,"even set");
        cut.limit=int(members.size()/2);
        cuts.push_back(cut);
    }
    must(!cuts.empty()&&cuts.size()<=1000,"cut count");
}
int schedule(const string &path){
    ifstream f(path);
    string line;
    int score=0,stated=-1,n=0;
    bool pairSeen[P]={};
    bool appearance[N][R]={};
    while(getline(f,line)){
        if(line.find("<ObjectiveValue ")!=string::npos){
            stated=field(line,"objective");
            must(field(line,"infeasibility")==0,"infeasibility");
        }
        if(line.find("<ScheduledMatch ")==string::npos)continue;
        int i=field(line,"home"),j=field(line,"away"),r=field(line,"slot");
        must(0<=i&&i<N&&0<=j&&j<N&&i!=j&&r>=0&&r<R,"invalid game");
        must(!pairSeen[indexOf[i][j]],"repeated meeting");
        pairSeen[indexOf[i][j]]=true;
        must(!appearance[i][r]&&!appearance[j][r],"team clash");
        appearance[i][r]=appearance[j][r]=true;
        score+=price[i][j][r];n++;
    }
    must(n==P && score==stated,"count or total");
    return score;
}
Integer potential(){
    Integer v;
    must(bool(cin>>v)&&v>=-1000000000&&v<=1000000000,"bad price");
    return v;
}
void leaf(const Domains &dom){
    ++leaves;
    Integer constant=0;
    auto d=base;
    for(int r=0;r<R;r++)for(int i=0;i<N;i++){
        Integer y=potential();constant+=y;
        for(int j=0;j<N;j++)if(i!=j)d[indexOf[i][j]][r]-=y;
    }
    for(const Cut& c:cuts){
        Integer q=-potential();
        must(q>=0,"negative penalty");
        constant-=q*c.limit;
        for(int e:c.edges)d[e][c.round]+=q;
    }
    // All accumulators fit int64_t. Even 1000 cuts of magnitude 10^9
    // can charge a column at most 10^12 in total cut prices.
    for(int e=0;e<P;e++){
        if(dom[e]==0)return;
        Integer priceFloor=INT64_MAX;
        for(int r=0;r<R;r++)if((dom[e]>>r)&1)priceFloor=min(priceFloor,d[e][r]);
        constant+=priceFloor;
    }
    minimumValue=min(minimumValue,constant);
    must(constant>10000LL*(target-1),"insufficient bound");
}
void tree(Domains dom,int depth){
    must(depth<100,"tree too deep");
    string op;
    must(bool(cin>>op),"truncated proof");
    if(op=="L")return leaf(dom);
    must(op=="B","invalid node");
    int k;
    must(bool(cin>>k)&&0<=k&&k<P*R,"branch range");
    int e=k/R;
    uint32_t bit=1u<<(k%R);
    must((dom[e]&bit)!=0,"unavailable branch");
    auto selected=dom;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(indexOf[i][j]==e){
        for(int u:{i,j})for(int v=0;v<N;v++)if(v!=u)selected[indexOf[u][v]]&=~bit;
    }
    selected[e]=bit;
    tree(selected,depth+1);
    dom[e]&=~bit;
    tree(dom,depth+1);
}
int main(int argc,char**argv)try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    must(argc==3,"Usage: verify TARGET SCHEDULE < tree.txt");
    target=stoi(argv[1]);
    must(0<target&&target<=15521,"target");
    readData();
    int old=schedule("data/MinCost26_SolALNS.xml"),now=schedule(argv[2]);
    must(old==15521&&now==11712,"no improvement");
    Domains dom;dom.fill((1u<<R)-1);
    tree(dom,0);
    string end;
    must(!(cin>>end)&&cin.eof(),"trailing proof data");
    cout<<"reference "<<old<<", new "<<now<<", leaves "<<leaves
        <<", weakest price "<<minimumValue<<"/10000, lower bound "<<target<<'\n';
    return 0;
}catch(const exception& e){
    cerr<<"REJECTED "<<e.what()<<'\n';
    return 1;
}
