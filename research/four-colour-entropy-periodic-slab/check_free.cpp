// Independent checker for free strips. Vertices carry ordered triples.
// Build the neighbourhood tables by direct inequality tests.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Big=__uint128_t;
using Row=vector<U>;
using T=array<int,3>;
void need(bool b,string msg){
    if(!b){cerr<<"rejected: "<<msg<<"\n";exit(1);}
}
string decimal(Big x){
    if(x<10)return to_string((int)x);
    return decimal(x/10)+to_string((int)(x%10));
}
vector<T> tiles;
int next_tile[24][11],link_id[24][24],neigh[24][11],level[9]={1};
bool ok(int a,int b){
    T u=tiles[a],v=tiles[b];
    return u[0]!=v[0] && u[1]!=v[1] && u[2]!=v[2];
}
int id(T t){
    auto j=find(tiles.begin(),tiles.end(),t);
    if(j==tiles.end())abort();
    return j-tiles.begin();
}
void setup(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a!=b && a!=c && b!=c)tiles.push_back({a,b,c});
    need(tiles.size()==24,"alphabet");
    for(int a=0;a<24;a++){
        int n=0;
        for(int b=0;b<24;b++)if(ok(a,b))neigh[a][n++]=b;
        need(n==11,"neighbours");
        T t=tiles[a];
        int map[4]={t[0],t[1],t[2],6-t[0]-t[1]-t[2]};
        fill_n(link_id[a],24,-1);
        for(int d=0;d<11;d++){
            T u=tiles[neigh[0][d]];
            int b=id({map[u[0]],map[u[1]],map[u[2]]});
            need(ok(a,b) && link_id[a][b]<0,"digit");
            link_id[a][b]=d;
            next_tile[a][d]=b;
        }
    }
    for(int j=1;j<=8;j++)level[j]=11*level[j-1];
}
// Lexicographic edge words; fill by permuting the three layers and
// reversing the path, using absolute triples throughout.
string tag(int w){return (w==2?"F":"W")+to_string(w);}
Row read_vector(string dir,int w){
    ifstream file(dir+(w==2?"/F":"/W")+to_string(w)+".0");
    Row a(level[w-1]);
    int count=0;
    for(int j=0;j<(int)a.size();j++)if(!a[j]){
        U v=0;
        need(bool(file>>v) && v>0 && v<=(w==2?100000000000ULL:1000000000ULL),tag(w)+" entry");
        count++;
        int x[7]={};
        for(int i=1;i<w;i++)x[i]=next_tile[x[i-1]][j/level[w-1-i]%11];
        T order{0,1,2};
        do{
            int f=0,r=0,prev=0;
            for(int i=0;i<w;i++){
                auto t=tiles[x[i]];
                int b=id({t[order[0]],t[order[1]],t[order[2]]});
                if(i){
                    f=11*f+link_id[prev][b];
                    r+=level[i-1]*link_id[b][prev];
                }
                prev=b;
            }
            if((a[f]&&a[f]!=v)||(a[r]&&a[r]!=v))abort();
            a[f]=a[r]=v;
        }while(next_permutation(order.begin(),order.end()));
        if(a[j]!=v)abort();
    }
    need((file>>ws).eof(),"extra values");
    need(count==(w==2?3:w==5?1264:148086),"entry count");
    cout<<tag(w)<<" entries "<<count<<endl;
    return a;
}
// After summing x0,...,x_{i-1}, store a prefix of output edges,
// the next input tile x_i relative to y_{i-1}, and the remaining
// input edges. Update all 24*11 middle possibilities in local storage.
struct Move {
    int dest=0,n=0,source[11];
};
Move moves[264];
void prepare(){
    bool seen[264]={};
    int k=0;
    // y_{i-1} = 012, y_i = a, x_{i+1} = c.
    for(int c=0;c<24;c++)for(int j=0;j<11;j++){
        int a=neigh[0][j];
        auto t=tiles[a];
        int ren[4]={3,3,3,3};
        for(int r=0;r<3;r++)ren[t[r]]=r;
        auto u=tiles[c];
        int gap=id({ren[u[0]],ren[u[1]],ren[u[2]]});
        Move &m=moves[k++];
        m.dest=gap*11+j;
        need(!seen[m.dest],"duplicate move");seen[m.dest]=true;
        for(int b:neigh[c])if(ok(a,b))m.source[m.n++]=11*b+link_id[b][c];
    }
}
template<int K>
void transform(U *data,int step){
    U tmp[264][K];
    for(auto &m:moves){
        auto d=tmp[m.dest];
        fill_n(d,K,0);
        for(int k=0;k<m.n;k++){
            auto src=data+m.source[k]*step;
            for(int l=0;l<K;l++)d[l]+=src[l];
        }
    }
    for(int j=0;j<264;j++)copy_n(tmp[j],K,data+j*step);
}
int weight(int a,int b){
    auto t=tiles[neigh[0][link_id[a][b]]];
    if(t[0]+t[1]+t[2]==3)return 5;
    int u[]={t[0],t[1],t[2],6-t[0]-t[1]-t[2]};
    return u[u[3]]==3?2:1;
}
struct Strip{
    int w,Q;
    Row data;
    Strip(int width):w(width),Q(level[w-2]),data(24*Q){}
    // Layout: x_i (24), then the w-2 digits. In each block of
    // 264 slots the two active axes are x_i and the current digit.
    template<class V> void apply(V v){
        #pragma omp parallel for collapse(2)
        for(int b=0;b<24;b++)for(int j=0;j<Q;j++){
            U s=0;
            for(int x:neigh[0])if(ok(x,b))s+=(w==2?1:weight(0,x))*v(link_id[x][b]*Q+j);
            data[b*Q+j]=s;
        }
        for(int P=1;P<Q;P*=11){
            int S=Q/P/11;
            // Blocks with disjoint fixed prefix and tail can be
            // handled in parallel. The 24-axis stays first.
            #pragma omp parallel for collapse(2)
            for(int p=0;p<P;p++)for(int j=0;j<S;j+=16){
                U *base=&data[p*11*S+j];
                if(j+16<=S) update<16>(base,S);
                else for(int k=j;k<S;k++)update<1>(base+(k-j),S);
            }
        }
    }
    template<int K> void update(U *base,int S){
        U block[264*K];
        for(int r=0;r<264;r++)copy_n(base+(r/11)*Q+(r%11)*S,K,block+r*K);
        transform<K>(block,K);
        for(int r=0;r<264;r++)copy_n(block+r*K,K,base+(r/11)*Q+(r%11)*S);
    }
    U last(int p,int j)const{
        U s=0;
        for(int b:neigh[neigh[0][j]])s+=(w==2?1:weight(neigh[0][j],b))*data[b*Q+p];
        return s;
    }
};
// Check lo/den <= (Tv)_i/v_i <= hi/den throughout.
Row check(string dir,int w,U lo,U hi,U den){
    Row v=read_vector(dir,w);
    Strip t(w);
    t.apply([&](int i){return v[i];});
    for(int p=0;p<t.Q;p++)for(int j=0;j<11;j++){
        Big z=Big(t.last(p,j))*den;
        U b=v[p*11+j];
        if(z<Big(lo)*b || z>Big(hi)*b)need(false,tag(w)+" inequality");
    }
    cout<<tag(w)<<" verified ["<<lo<<","<<hi<<"] / "<<den<<endl;
    return v;
}
// W9 has no table on disk. Its positive trial vector is specified
// by the shorter tables, using the overlapping middle five columns.
void rayleigh(string dir,const Row &v5,const Row &v7){
    need(*min_element(v5.begin(),v5.end())>=210000000ULL,"denominator");
    need(*min_element(v7.begin(),v7.end())>=90000000ULL,"numerator");
    auto entry=[&](int i)->U{
        return Big(v7[i/121])*v7[i%level[6]]/(100*v5[(i/121)%level[4]]);
    };
    Strip t(9);
    vector<uint32_t> v9(level[8]);
    #pragma omp parallel for
    for(int i=0;i<level[8];i++)v9[i]=entry(i);
    ifstream cert(dir+"/moments");
    for(int step=0;step<3;step++){
        t.apply([&](int i){return v9[i];});
        Big a=0,b=0;
        #pragma omp parallel for reduction(+:a,b)
        for(int p=0;p<t.Q;p++)for(int j=0;j<11;j++){
            U v=v9[p*11+j], image=t.last(p,j);
            if(step<2){
                U next=image/54270000;
                if(next==0 || next>100000000)abort();
                v9[p*11+j]=next;
            }
            a+=Big(v)*image;
            b+=Big(v)*v;
        }
        string num,den;
        need(bool(cert>>num>>den) && num==decimal(a) && den==decimal(b),
             "W9 moments at step "+to_string(step));
        cout<<"W9 step "<<step<<" verified "<<num<<" / "<<den<<endl;
        if(step==2)need(b>0 && a>54271688*b,"Rayleigh inequality");
    }
    need((cert>>ws).eof(),"extra moments");
}
int main(int argc,char**argv){
    string dir=argc>=2?argv[1]:"cert";
    setup();prepare();
    check(dir,2,6250529247ULL,6250529249ULL,100000000);
    Row v5=check(dir,5,49660835000ULL,49660837000ULL,1000000);
    Row v7=check(dir,7,16416151900ULL,16416152300ULL,10000);
    rayleigh(dir,v5,v7);
}
