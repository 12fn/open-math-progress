// Standalone integer checker for the diagonal upper certificate D7.
// No code or precomputed tables from the vector finder.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using Tile = array<int,3>;
void require(bool ok,const string &why){
    if(!ok){cerr<<"D7 rejected: "<<why<<'\n';exit(1);}
}
constexpr int B=24*24*24*24*24;
constexpr int M=24*B;
vector<Tile> tiles;
int rename_at[24][24], layer[3][3][24];
vector<int> nb[24], shared[24][24];
bool adj(int a,int b){
    for(int i=0;i<3;i++)if(tiles[a][i]==tiles[b][i])return false;
    return true;
}
int index_of(Tile t){
    for(int i=0;i<24;i++)if(tiles[i]==t)return i;
    abort();
}
void alphabet(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++)
        if(a!=b && b!=c && a!=c)tiles.push_back({a,b,c});
    require(tiles.size()==24,"alphabet");
    for(int a=0;a<24;a++){
        Tile t=tiles[a];
        for(int r=0;r<3;r++)for(int f:{1,2})
            layer[r][f][a]=index_of({t[r],t[(r+f)%3],t[(r+2*f)%3]});
        int map[4]={3,3,3,3};
        for(int k=0;k<3;k++)map[tiles[a][k]]=k;
        for(int b=0;b<24;b++){
            auto t=tiles[b];
            for(int &x:t)x=map[x];
            rename_at[a][b]=index_of(t);
            if(adj(a,b))nb[a].push_back(b);
            for(int c=0;c<24;c++)if(adj(a,c)&&adj(b,c))shared[a][b].push_back(c);
        }
        require(nb[a].size()==11,"degree");
    }
}
// Expand in ascending order of the first still unlabelled normalized row.
// A simultaneous layer permutation, rotation or reflection preserves the
// value by construction. No symmetry reduction of the output test.
vector<int> label(M,-1);
vector<U> val;
void expand(string dir){
    ifstream in;
    for(int j=0;j<M;j++)if(label[j]<0){
        int id=val.size();
        if(id%300000==0){
            if(in.is_open())in.close();
            in.open(dir+"/D7."+to_string(id/300000));
            require(in.good(),"file open");
        }
        U v=0;
        require(bool(in>>v) && v>0 && v<=100000000000ULL,"entry");
        val.push_back(v);
        if(val.size()%300000==0)require((in>>ws).eof(),"trailing entry");
        int a[7]={},z=j;
        for(int k=6;k>0;k--){a[k]=z%24;z/=24;}
        for(int s=0;s<7;s++)for(int e:{-1,1})
            for(int r=0;r<3;r++)for(int f:{1,2}){
                int num=0,base=0;
                for(int k=0;k<7;k++){
                    int b=layer[r][f][a[(s+7+e*k)%7]];
                    if(k==0)base=b;
                    else num=24*num+rename_at[base][b];
                }
                if(label[num]>=0 && label[num]!=id)require(false,"overlap");
                label[num]=id;
            }
        if(label[j]!=id)require(false,"missing identity");
    }
    require((in>>ws).eof(),"trailing entry");
    require(val.size()==2279812,"entry count");
    cout<<"D7 entries "<<val.size()<<endl;
}
// Fix y0=012 and y6=end. Sum out x0 first. Rotate x to start at x1,
// so that the sum over x0 is over low-order digits. The final index
// uses the 11 possible x6. Other coordinates have 24 slots each.
void verify_end(int end,vector<U> &a){
    #pragma omp parallel for collapse(2)
    for(int h=0;h<11;h++)for(int block=0;block<B/24;block++){
        int x1=nb[0][h],z=block,p=0,shift=1;
        for(int i=0;i<4;i++){
            p+=shift*rename_at[x1][z%24];z/=24;shift*=24;
        }
        for(int j=0;j<11;j++){
            int x6=nb[end][j];
            int base=(24*p+rename_at[x1][x6])*24;
            U sum=0;
            for(int x0:shared[0][end])sum+=val[label[base+rename_at[x1][x0]]];
            a[(x1*(B/24)+block)*11+j]=sum;
        }
    }
    // Replace x1,...,x5 by y1,...,y5. Valid old slots satisfy
    // x_i ~ y_{i-1}. Write just the slots y_i ~ x_{i+1}.
    for(int i=1,P=1;i<=5;i++,P*=24){
        int S=(11*B)/(P*24);
        #pragma omp parallel for collapse(2)
        for(int p=0;p<P;p++)for(int j=0;j<S;j++){
            int prev=i==1?0:p%24;
            int next=i==5?nb[end][j]:j/(S/24);
            U *b=a.data()+p*24*S+j;
            U tmp[24];
            for(int y:nb[next]){
                U sum=0;
                for(int x:shared[prev][y])sum+=b[x*S];
                tmp[y]=sum;
            }
            for(int y:nb[next])b[y*S]=tmp[y];
        }
    }
    // All 24^5 choices of y1,...,y5. Add the final x6.
    int failures=0;
    #pragma omp parallel for reduction(+:failures)
    for(int p=0;p<B;p++){
        U sum=0;
        for(int j=0;j<11;j++)if(adj(p%24,nb[end][j]))sum+=a[p*11+j];
        // 11^7 * 10^11 < 2^64; use 128 bits after scaling.
        if((__uint128_t)sum*10 > 2130504ULL*val[label[24*p+end]])failures++;
    }
    require(!failures,"upper inequality for end "+to_string(end));
}
int main(int argc,char**argv){
    alphabet();expand(argc>1?argv[1]:"cert");
    vector<U> a(B*11);
    for(int last=0;last<24;last++){
        verify_end(last,a);
        cout<<" "<<last<<flush;
    }
    cout<<"\nD7 verified on "<<M<<" normalized rows: Dv <= (2130504/10)v\n";
}
