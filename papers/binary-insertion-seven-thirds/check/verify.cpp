// Second program for the ten-letter check, both constructions and all upper bounds, with different methods.
// Reads the same data files as lower.py and upper.py from the current directory. C++17.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
void check(bool b) { if (!b) throw runtime_error("certificate check failed"); }
vector<string> file(string name) {
    ifstream f(name);
    vector<string> a;
    for (string s; f>>s;) a.push_back(s);
    check(f.eof() && !a.empty());
    return a;
}
bool period(const string& w,int p) {
    for(int j=p;j<(int)w.size();++j) if(w[j]!=w[j-p])return false;
    return true;
}
// Raw character comparisons. After a mismatch, every candidate start up
// to and including the lower index in that comparison is impossible.
bool clean(const string& w,bool strict=false) {
    int n=w.size();
    for(int p=1;7*p<=3*n;p++){
        int m=strict?(4*p+2)/3:4*p/3+1;
        for(int i=0;i+m+p<=n;){
            int j=i+m-1;
            while(j>=i && w[j]==w[j+p]) --j;
            if(j<i)return false;
            i=j+1;
        }
    }
    return true;
}
void strict_test(){
    int count=0, cases=0;
    for(int i=0;i<1024;i++){
        string s;
        for(int j=0;j<10;j++) s+=char('0'+((i>>j)&1));
        if(!clean(s,true))continue;
        count++;
        for(char c : {'0','1'}){
            check(!clean(s.substr(0,5)+c+s.substr(5),true)); cases++;
        }
    }
    check(count==48 && cases==96);
    check(clean("00101100",true)&&clean("001001100",true));
    cout<<"strict "<<count<<" words, "<<cases<<" failures\n";
}
string image(const string& s,const vector<string>& B) {
    string t;
    for(char a:s)t+=B.at(a-'0');
    return t;
}
string bits(const string& t) {
    string w;
    char b='0';
    for(char a:t){
        w+=b;
        if(a=='2') w+=b;
        b^=1;
    }
    return w;
}
// For a run-displacement d, the middle d runs determine the period.
// End runs can be partial. For each residue, enumerate lengths 1 and 2.
// DP[p] stores the largest word length attainable at period sum p.
bool free_choices(const string& t) {
    int n=t.size();
    for(int l=0;l<n;l++) for(int d=2;l+2*d<n;d+=2){
        int r=l+2*d;
        for(int u=1;u<d;u++){
            char x=t[l+u],y=t[l+d+u];
            if(x!='3'&&y!='3'&&x!=y){r=n;break;}
        }
        for(;r<n && r<=l+3*d;r++){
            int lo=d,hi=2*d;
            vector<int> dp(2*d+1,-1);
            dp[0]=0;
            for(int j=0;j<d;j++){
                bool any=false;
                vector<int> a(2*d+1,-1);
                for(char c : {'1','2'}){
                    int total=0;
                    for(int k=l+j;k<=r;k+=d){
                        if(t[k]=='3'||t[k]==c)total+=c-'0';
                        else if(k==l||k==r)total++;
                        else {total=-1;break;}
                    }
                    if(total<0)continue;
                    any=true;
                    for(int p=j;p<=2*j;p++) if(dp[p]>=0)
                        a[p+c-'0']=max(a[p+c-'0'],dp[p]+total);
                }
                if(!any){hi=-1;break;}
                dp.swap(a);
            }
            if(hi<0)break; // an interior conflict persists as the interval grows
            for(int p=lo;p<=hi;p++) if(3*dp[p]>7*p)return false;
        }
    }
    return true;
}
bool brute(string t){
    auto i=t.find('3');
    if(i==string::npos)return clean(bits(t));
    t[i]='1';
    if(!brute(t))return false;
    t[i]='2';
    return brute(t);
}
void compare(string t){
    check(brute(t)==free_choices(t));
    if(t.size()<8)for(char c:{'1','2','3'})compare(t+c);
}
set<string> factors(const vector<string>& F,int k){
    // Iterate to a sufficiently rich prefix, then prove closure.
    string w="0";
    while(w.size()<1024) w=image(w,F);
    set<string> S;
    for(int i=0;i+k<=(int)w.size();i++)S.insert(w.substr(i,k));
    for(auto s:S){
        auto v=image(s,F);
        for(int i=0;i+k<=(int)v.size();i++) check(S.count(v.substr(i,k)));
    }
    return S;
}
void lower(vector<string>B,bool ind){
    int k=ind?9:18, r=ind?14:39, cap=ind?48:120;
    vector<string> F=ind?vector<string>{"012","02","1"}:vector<string>{"001","00111"};
    vector<int> lengths=ind?vector<int>{72,26,72}:vector<int>{43,75};
    vector<int> counts=ind?vector<int>{7,3,7}:vector<int>{6,10};
    for(unsigned j=0;j<B.size();j++){
        auto t=B[j];
        check(t.find_first_not_of("123")==string::npos);
        check((int)bits(t).size()==lengths[j] && count(t.begin(),t.end(),'3')==counts[j]);
        check(t.front()!='3'&&t.back()!='3'&&t.find("33")==string::npos);
        check((t.size()%2)==(!ind||j!=1));
    }
    auto S=factors(F,k);
    map<string,int> label;
    int low=9999;
    for(auto s:S){
        if(!ind)for(int i=2;i<=8;i+=2)check(s.substr(0,i)!=s.substr(i,i));
        string t=image(s,B), mid=image(s.substr(1,k-2),B);
        low=min(low,(int)bits(mid).size());
        check(low>7*cap && (int)mid.size()>2*r+1);
        int z=0;
        for(char a:s)for(int j=0;j<(int)B[a-'0'].size();j++,z++){
            if(z<r||z+r>=(int)t.size())continue;
            auto u=t.substr(z-r,2*r+1);
            check((int)bits(u).size()+(ind?count(u.begin(),u.end(),'3'):1)<=unsigned(cap));
            int code=100*((a-'0')%2)+j;
            if(label.count(u))check(label[u]==code);
            label[u]=code;
        }
        if(ind)check(free_choices(t));
        else{
            auto w=bits(t);
            check(clean(w));
            int p=0;
            for(char a:t){
                if(a=='3')check(clean(w.substr(0,p)+w[p]+w.substr(p)));
                p+=1+(a=='2');
            }
        }
    }
    for(auto& [x,a]:label)for(auto& [y,b]:label)if(a<b){
        int different=0;
        for(int j=0;j<=2*r;j++){
            if(ind) different+=(x[j]!=y[j]&&x[j]!='3'&&y[j]!='3');
            else different+=((x[j]=='2')!=(y[j]=='2'));
        }
        check(different>=(ind?1:2));
    }
    cout<<(ind?"independent":"single")<<" sources "<<S.size()<<" min interior "<<low<<" contexts "<<label.size()<<endl;
}
// Aho-Corasick trie with explicit failure links. No language minimization.
struct AC {
    struct Node {
        array<int,4> go{};
        int fail=0;
        bool stop=false;
    };
    vector<Node> tree{Node()};
    int first;
    explicit AC(char start):first(start){}
    void insert(const string& x){
        int i=0;
        for(char c:x){
            int a=c-first;
            check(a>=0&&a<4);
            if(!tree[i].go[a]){
                tree[i].go[a]=tree.size();
                tree.emplace_back();
            }
            i=tree[i].go[a];
        }
        tree[i].stop=true;
    }
    void finish(){
        queue<int> q;
        for(int i:tree[0].go)if(i)q.push(i);
        while(!q.empty()){
            int i=q.front();q.pop();
            Node &v=tree[i], &u=tree[v.fail];
            v.stop|=u.stop;
            for(int a=0;a<4;a++){
                int j=v.go[a];
                if(!j)v.go[a]=u.go[a];
                else {tree[j].fail=u.go[a];q.push(j);}
            }
        }
    }
    int step(int i,const string& x)const{
        for(char c:x){
            i=tree[i].go.at(c-first);
            if(tree[i].stop)return -1;
        }
        return i;
    }
};
void upper(bool ind,int H,int K,int a,int b,string cycle){
    string tag=ind?"_I.txt":"_S.txt";
    AC binary('0'),runs('1');
    bool full=cycle.empty();
    for(auto s:file("words"+tag)){
        check(s.find_first_not_of("01")==string::npos);
        int p=1;
        while(!period(s,p))p++;
        if(int(s.size())*K<H*p){ check(!full);continue; }
        binary.insert(s);
    }
    auto entries=full?file("runs"+tag):vector<string>{};
    check(entries.size()%5==0);
    for(unsigned i=0;i<entries.size();i+=5){
        auto s=entries[i],t=entries[i+1];
        int a=stoi(entries[i+2]), b=stoi(entries[i+3]), p=stoi(entries[i+4]);
        check(s.size()==t.size()&&t.find_first_not_of("12")==string::npos);
        int edits=0;
        for(unsigned j=0;j<s.size();j++){
            if(s[j]=='3')edits+=t[j]=='2';
            else check(t[j]==s[j]);
        }
        check(ind||edits<=1);
        auto w=bits(t);
        check(a>=0 && b>=0 && a+b<(int)w.size() && p>0);
        w=w.substr(a,w.size()-a-b);
        check(period(w,p)&&K*(int)w.size()>=H*p);
        runs.insert(s);
    }
    binary.finish();
    runs.finish();
    // States keep the unedited history separate, including when an edited
    // history has the same trie node. In mode 1 use all histories for edits.
    using State=tuple<int,int,int,vector<int>>;
    map<State,int> id;
    vector<State> work;
    auto put=[&](State u){
        auto [it,fresh]=id.emplace(u,(int)work.size());
        if(fresh)work.push_back(u);
        return it->second;
    };
    put({0,0,0,{}});
    vector<array<int,4>> graph;
    for(unsigned i=0;i<work.size();i++){
        auto [v,u,c,edited]=work[i];
        array<int,4> dest;
        dest.fill(-1);
        string x(1,'0'+c),y(1,'1'-c);
        for(int j=0;j<4;j++){
            int z=runs.step(v,string(1,'1'+j));
            if(z<0)continue;
            string a=j%2?x+x:x;
            int base=binary.step(u,a);
            if(base<0)continue;
            vector<int> f;
            for(int h:edited)f.push_back(binary.step(h,a));
            if(j>=2){
                string changed=j==2?x+x:x+y+x;
                f.push_back(binary.step(u,changed));
                if(ind)for(int h:edited)f.push_back(binary.step(h,changed));
            }
            sort(f.begin(),f.end());
            if(!f.empty()&&f.front()<0)continue;
            f.erase(unique(f.begin(),f.end()),f.end());
            dest[j]=put({z,base,1-c,f});
        }
        graph.push_back(dest);
    }
    int n=graph.size();
    array<int,4> gain={-a,-2*a,(ind?1:2)*b-a,b-2*a};
    // Reverse inequalities. h[i] bounds the weight of a future path from i.
    vector<int> h(n);
    bool again=true;
    int round=0;
    while(again){
        check(++round<=n+1);
        again=false;
        for(int i=n-1;i>=0;--i)for(int j=0;j<4;j++){
            int v=graph[i][j];
            if(v<0)continue;
            if(h[i]<h[v]+gain[j]){
                h[i]=h[v]+gain[j];
                check(h[i]<10000000);
                again=true;
            }
        }
    }
    if(full)check(*max_element(h.begin(),h.end())==(ind?138:14720));
    auto seq=full?file("cycle"+tag):vector<string>{cycle};
    check(seq.size()==1);
    set<int> seen;
    int at=0;
    while(seen.insert(at).second){
        int sum=0;
        for(char c:seq[0]){
            sum+=gain.at(c-'1');
            at=graph[at].at(c-'1');
            check(at>=0);
        }
        check(sum==0);
    }
    cout<<"upper "<<a<<"/"<<b<<" unminimized states "<<n<<" reverse potential "<<*max_element(h.begin(),h.end())<<endl;
}
int main(){
    strict_test();
    compare("");
    auto tiles=file("blocks.txt");
    check(tiles.size()==5);
    lower({tiles[0],tiles[1],tiles[2]},true);
    lower({tiles[3],tiles[4]},false);
    upper(true,397,170,3,29,"");
    upper(false,1541,660,376,1379,"");
    ifstream f("caps.txt");
    char m;
    int H,K,a,b,checked=0;
    string s;
    while(f>>m>>H>>K>>a>>b>>s){
        check(m=='I'||m=='S');
        upper(m=='I',H,K,a,b,s);
        checked++;
    }
    check(checked==8);
}
