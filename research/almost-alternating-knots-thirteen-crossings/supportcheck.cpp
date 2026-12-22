// Enumerate simple supports on v vertices, the first two distinguished.
// Encode ij for i<j by bit j*(j-1)/2+i.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int v,goal,limit;
int pos(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
U bit(int i,int j){return U(1)<<pos(i,j);}
int pc(U x){return __builtin_popcountll(x);}
struct Graph{
 int n;
 U e;
 int adj[12]={},deg[12]={},p[12]={};U best=0;
 Graph(int n,U e):n(n),e(e){
    for(int j=0;j<n;j++){
        for(int i=0;i<j;i++)if(bit(i,j)&e){adj[i]|=1<<j;adj[j]|=1<<i;}
    }
    for(int j=0;j<n;j++)deg[j]=pc(adj[j]);
 }
 void label(int i,int available,U code){
    if(i==n){best=max(best,code);return;}
    int maxval=-1,choose=0;
    for(int x=available;x;x&=x-1){
        int j=__builtin_ctz(x);
        int w=deg[j];
        for(int k=0;k<i;k++)w=2*w+((adj[j]>>p[k])&1);
        if(w>maxval)choose=0,maxval=w;
        if(w==maxval)choose|=1<<j;
    }
    for(int x=choose;x;x&=x-1){
        int j=__builtin_ctz(x);
        U c=code;p[i]=j;
        for(int k=0;k<i;k++)if(adj[j]>>p[k]&1)c|=bit(i,k);
        label(i+1,available^(1<<j),c);
    }
 }
 U key(bool marked){
    if(!marked)label(0,(1<<n)-1,0);
    else for(int j=0;j<=1;j++){
        p[0]=j;p[1]=1-j;
        label(2,(1<<n)-4,1);
    }
    return best;
 }
 bool biconnected(){
    for(int k=0;k<n;k++){
        int allowed=((1<<n)-1)^(1<<k),done=0,q=allowed&-allowed;
        while(q){int a=__builtin_ctz(q);done|=1<<a;q=(q|adj[a])&allowed&~done;}
        if(done!=allowed)return false;
    }
    return true;
 }
};
set<U> interior(int n){
 if(n==1)return {0};
 set<U> result;
 for(U e:interior(n-1))for(int i=0;i<1<<(n-1);i++){
    U s=e|(U(i)<<pos(0,n-1));
    if(n>=3&&pc(s)>3*n-6)continue;
    result.insert(Graph(n,s).key(false));
 }
 return result;
}
long long tested,passed;
unordered_set<U> visited;
int mask[12];vector<pair<int,int>> E;
int weight[32]; // regular edges of the simple support
vector<U> pairs2,sep3; // separating cuts of size two, three
vector<U> other; // nonseparating cuts of size two
vector<U> low;
int cap;
void cover(U raised,int cost,int i){
 if(cost>cap)return;
 while(i<int(pairs2.size())&&(pairs2[i]&raised))i++;
 if(i<int(pairs2.size())){
    U z=pairs2[i];
    cover(raised|(z&-z),cost+1,i+1);
    cover(raised|(z&(z-1)),cost+1,i+1);
    return;
 }
 // Two-edge cuts avoiding the mark give parallel dual edges.
 int m=E.size(),rep[32];iota(rep,rep+m,0);int score=0;
 for(U c:other)if(!(c&raised)){
    int a=__builtin_ctzll(c),b=__builtin_ctzll(c&(c-1));rep[b]=min(a,rep[b]);
 }
 for(int j=0;j<m;j++)score+=j!=rep[j];
 // Three-edge cuts separating the marked ends, up to parallel dual copies.
 vector<U> paths;
 for(U z:low)paths.push_back(z);
 for(U z:pairs2)if(pc(z&raised)==1)paths.push_back(z);
 for(U z:sep3)if(!(z&raised))paths.push_back(z);
 set<U> pathClasses;
 for(U c:paths){
    U z=0;
    for(U b=c;b;b&=b-1)z|=U(1)<<rep[__builtin_ctzll(b)];
    pathClasses.insert(z);
 }
 score+=pathClasses.size();
 if(score<goal)return;
 passed++;
 string line(v*(v-1)/2-1,'0');
 for(int j=0;j<m;j++){
    auto [x,y]=E[j];int index=x*(2*v-x-1)/2+y-x-2;
    line[index]='0'+(weight[j]==3?3:1+((raised>>j)&1));
 }
 cout<<line<<'\n';
}
void support(U S){
 tested++;E.clear();fill(mask,mask+12,0);
 for(int j=1;j<v;j++)for(int i=0;i<j;i++)if(i+j!=1&&(S&bit(i,j))){
    mask[i]|=1<<E.size();mask[j]|=1<<E.size();E.emplace_back(i,j);
 }
 cap=999;
 int common=0;for(int k=2;k<v;k++)common+=bool(S&bit(k,0))&&bool(S&bit(k,1));
 if(common!=1)cap=limit;
 pairs2.clear();sep3.clear();other.clear();low.clear();fill(weight,weight+32,1);
 int c=0,last=0;
 for(int k=1;k<(1<<(v-1));k++){
    int j=__builtin_ctz(k)+1;
    c^=mask[j];last^=1<<j;
    int r=pc(c);
    if(last&2){
        if(r==1){low.push_back(c);weight[__builtin_ctz(c)]=3;}
        if(r==2)pairs2.push_back(c);
        if(r==3)sep3.push_back(c);
    }else if(r==2)other.push_back(c);
 }
 if(int(low.size()+pairs2.size()+sep3.size()+other.size())<goal)return;
 // Edges already tripled must be suppressed in all larger cuts.
 U raised=0;for(U z:low)raised|=z;
 cover(raised,E.size()+2*low.size(),0);
}
int main(int argc,char**argv){
 v=stoi(argv[1]);goal=stoi(argv[2]);limit=stoi(argv[3]);int n=v-2;
 if(v<3||v>11)return 1;
 auto cores=interior(n);
 cerr<<"interiors "<<cores.size()<<endl;
 long long index=0;
 for(U e:cores){
    visited.clear(); // a marked isomorphism restricts to an interior isomorphism
    if(argc>4&&index++%stoi(argv[4])!=stoi(argv[5]))continue;
    Graph G(n,e);
    U base=1,attach[2][12]={};
    int both=0,either=0;
    for(int i=0;i<n;i++){
        if(G.deg[i]==0)both|=1<<i;
        if(G.deg[i]<=1)either|=1<<i;
        for(int j=0;j<i;j++)if(bit(i,j)&e)base|=bit(i+2,j+2);
        for(int j=0;j<2;j++)attach[j][i]=bit(i+2,j);
    }
    int maxedges=3*v-7-pc(e);
    if(maxedges<2)continue;
    // A cut of size 2 not separating the mark, or a cut of size 3
    // separating it with a common neighbor, restricts to an interior cut of size <=2.
    vector<pair<int,int>> cuts;
    int span[12]={},rank=0;
    for(int h=0;h<(1<<n);h++){
        int b=0;
        for(int i=h;i;i&=i-1)b+=pc(G.adj[__builtin_ctz(i)]&~h);
        if(b>2)continue;
        cuts.emplace_back(h,b);
        int x=h;while(x){
            int t=__builtin_ctz(x);
            if(!span[t]){rank++;span[t]=x;break;}
            x^=span[t];
        }
    }
    bool enough=rank+1>=goal;
    if(!enough && pc(e)+2>limit)continue;
    for(int a=1;a<1<<n;a++)if((a&both)==both){
        if(pc(a)*2>maxedges)continue;
        U left=base;
        for(int z=a;z;z&=z-1)left|=attach[0][__builtin_ctz(z)];
        for(int b=1;b<1<<n;b++){
            if((b&both)!=both||((a|b)&either)!=either||pc(a)>pc(b))continue;
            int sz=pc(a)+pc(b);
            if(sz>maxedges||(pc(a&b)!=1&&sz+pc(e)>limit))continue;
            if(pc(a&b)==1){
                if(!enough)continue;
                int count=0;
                for(auto [h,d]:cuts){
                    int u=pc(h&a),w=pc(h&b);
                    count+=h!=0&&d+u+w<=2;
                    count+=d+pc(a)-u+w<=3;
                }
                if(count<goal)continue;
            }
            U S=left;
            for(int z=b;z;z&=z-1)S|=attach[1][__builtin_ctz(z)];
            Graph H(v,S);if(!H.biconnected())continue;
            auto key=H.key(true);
            if(!visited.insert(key).second)continue;
            support(key);
        }
    }
 }
 cerr<<"tested "<<tested<<" passed "<<passed<<endl;
}
