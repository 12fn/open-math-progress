#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Bits=__uint128_t;
struct Row{Bits seen; array<int,7> w;};
vector<Row> rows;
int n,k,goal;
void generate(int c,int pos,int next,Row r,Bits twice){
    if(pos==k){
        sort(r.w.begin(),r.w.begin()+k);
        rows.push_back(r);
        return;
    }
    for(int i=next;i<n;i++){
        int j=(n+c-i)%n;
        if(j<=i) continue;
        Row t=r;
        Bits sat=twice;
        t.w[pos]=i; t.w[pos+1]=j;
        bool ok=true;
        for(int a=pos;a<=pos+1;a++){
            for(int b=0;b<a;b++){
                int z=abs(t.w[a]-t.w[b]);z=min(z,n-z);
                Bits bit=Bits(1)<<z;
                if(bit&sat)ok=false;
                sat|=bit&t.seen;
                if(2*z==n)sat|=bit;
                t.seen|=bit;
            }
        }
        if(ok)generate(c,pos+2,i+1,t,sat);
    }
}
vector<int> sets[12]; int taken[12]; long long nodes=0;
bool dfs(int depth){
    if(depth==goal)return true;
    nodes++;
    auto &ls=sets[depth],&out=sets[depth+1];
    for(int i=0;i+(goal-depth)<=(int)ls.size();++i){
        int x=ls[i];
        taken[depth]=x;
        if(depth+1==goal) return true;
        out.clear();
        auto R=rows[x].seen;
        for(size_t j=i+1;j<ls.size();++j){
            int y=ls[j];
            if(!(R&rows[y].seen))out.push_back(y);
        }
        if((int)out.size()>=goal-depth-1 && dfs(depth+1)) return true;
    }
    return false;
}
int main(int argc,char**argv){
    if (argc != 3) return 2;
    n=atoi(argv[1]); k=atoi(argv[2]);
    if (!((173<=n && n<=179 && k==6) || (163<=n && n<=167 && k==7))) return 2;
    goal=(k==6?9:6);
    generate(0,k%2,0,{},{});
    if(k==6&&n%2==0)generate(1,0,0,{},{});
    sort(rows.begin(),rows.end(),[](auto a,auto b){return a.seen<b.seen;});
    rows.erase(unique(rows.begin(),rows.end(),[](auto a,auto b){return a.seen==b.seen;}),rows.end());
    mt19937 rng(n);
    shuffle(rows.begin(),rows.end(),rng);
    for(int i=0;i<(int)rows.size();i++)sets[0].push_back(i);
    cerr<<n<<' '<<rows.size()<<" masks\n";
    if(!dfs(0)) return 1;
    cerr<<n<<" found in "<<nodes<<"\n";
    for(int i=0;i<goal;i++){
        for(int j=0;j<k;j++)cout<<rows[taken[i]].w[j]<<(j==k-1?'\n':' ');
    }
}
