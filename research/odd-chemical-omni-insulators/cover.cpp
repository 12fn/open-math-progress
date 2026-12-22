// Check cubic kernel files. Compute automorphism counts and reject duplicates.
#include <bits/stdc++.h>
using namespace std;
void need(bool b){if(!b)throw runtime_error("kernel check failed");}
int n;
using U=uint64_t;
struct Graph {
 int M[22][22]={}, nbr[22][3];
 U color[22];
 int factor=1;
 U parse(string line){
    need(int(line.size())==3*n);
    int deg[22]={};
    for(int j=0;j<3*n;j+=2){
        int x=line[j]-'A',y=line[j+1]-'A';
        need(0<=x&&x<y&&y<n&&deg[x]<3&&deg[y]<3);
        nbr[x][deg[x]++]=y;nbr[y][deg[y]++]=x;
        M[x][y]++; M[y][x]++;factor*=M[x][y];
    }
    // A cubic loopless graph on >=2 vertices is bridgeless and connected
    // iff deleting any vertex leaves it connected.
    for(int root=0;root<n;root++){
        int q[22]={root},end=1,dist[22]={};
        dist[root]=1;U val=0;
        for(int i=0;i<end;i++){
            int u=q[i];
            for(int v:nbr[u])if(!dist[v])dist[v]=dist[u]+1,q[end++]=v;
        }
        need(end==n);
        for(int u=0;u<n;u++)for(int v:nbr[u]){
            U term=dist[u]*1000+dist[v]*10+M[u][v];
            term*=0x97db6023aaf22155ULL;
            val+=term^(term>>31);
        }
        color[root]=val;
        bool marked[22]={};marked[root]=true;
        q[0]=(root+1)%n;marked[q[0]]=true;end=1;
        for(int i=0;i<end;i++)for(int v:nbr[q[i]])if(!marked[v])q[end++]=v,marked[v]=true;
        need(end==n-1);
    }
    for(int t=0;t<4;t++){
        U h[22];
        for(int i=0;i<n;i++){
            U v=color[i]*127;
            for(int j:nbr[i])v+=color[j];
            v*=0xe29b55741dc43923ULL;h[i]=v^(v>>33);
        }
        copy_n(h,n,color);
    }
    return accumulate(color,color+n,U(0));
 }
};
struct Match {
 Graph &g,&h;
 int x[22],y[22];
 int count(int k){
    if(k==n)return 1;
    int i=0,best=-1,ref=-1;
    for(int a=0;a<n;a++)if(x[a]<0){
        int score=0,r=-1;
        for(int j:g.nbr[a])if(x[j]>=0)r=x[j],score++;
        if(score>best)best=score,i=a,ref=r;
    }
    int ans=0;
    for(int b=0;b<n;b++)if(y[b]<0&&g.color[i]==h.color[b]&&(ref<0||h.M[b][ref])){
        bool ok=true;
        for(int j:g.nbr[i])if(x[j]>=0&&g.M[i][j]!=h.M[b][x[j]])ok=false;
        for(int j:h.nbr[b])if(y[j]>=0&&h.M[b][j]!=g.M[i][y[j]])ok=false;
        if(ok){
            x[i]=b;y[b]=i;
            ans+=count(k+1);
            x[i]=y[b]=-1;
        }
    }
    return ans;
 }
 int run(){fill_n(x,n,-1);fill_n(y,n,-1);return count(0);}
};
int main(int argc,char **argv){
 need(argc==2);n=stoi(argv[1]);need(n>0&&n<=20&&n%2==0);
 unordered_multimap<U,string> seen;
 map<int,int> hist;
 string line;
 while(getline(cin,line)){
    Graph g;U key=g.parse(line);
    auto [a,b]=seen.equal_range(key);
    for(;a!=b;++a){Graph h;h.parse(a->second);need((Match{g,h}.run()==0));}
    seen.emplace(key,line);
    int aut=Match{g,g}.run();need(aut>0);
    hist[aut*g.factor]++;
 }
 need(cin.eof());
 for(auto [a,b]:hist)cout<<a<<" "<<b<<"\n";
}
